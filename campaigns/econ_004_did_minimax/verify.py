#!/usr/bin/env python3
"""
Self-Contained Exact-Rational & Numerical Verification Runner for Campaign ECON-004.

Produces campaigns/econ_004_did_minimax/verification.json with:
- SHA-256 hashes of immutable SPEC.md and oracle.py
- Admissibility & BLUE/Minimax-Bias checks (<1e-11 float + exact 0 in Fraction)
- Exact-rational primal & dual certificates for Theorem 1 (C=1 dominance) and
  Theorem 2 (disproof of WorstCaseBias(CS-NT) <= WorstCaseBias(BJS) for C >= 3)
- Exact-rational & saddle-point (<1e-8) verification of Showcase Panels (a), (b), (c)
- Existence check of fig_econ_004_showdown.png
"""

from __future__ import annotations

import hashlib
import json
import sys
import time
import warnings
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np

warnings.filterwarnings("ignore", category=RuntimeWarning)

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

import oracle as o  # noqa: E402


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_counterexample_exact(
    label: str,
    T: int,
    g: tuple[int, ...],
    p_frac: tuple[Fraction, ...],
    eps_frac: Fraction,
    M_frac: Fraction,
    compare_est: str = "BJS",
) -> dict[str, Any]:
    """Certify in 100% exact Fraction arithmetic that WorstCaseBias(compare_est) < WorstCaseBias(CS-NT)."""
    panel = o.PanelSpec(T=T, g=g, p=p_frac)
    W_nt = o.weights_cs_nt_exact(panel)
    if compare_est == "BJS":
        W_cmp = o.weights_bjs_exact(panel)
    elif compare_est == "CS-NYT":
        W_cmp = o.weights_cs_nyt_exact(panel)
    else:
        raise ValueError(f"Unknown compare_est={compare_est}")

    adm_nt = o.check_admissibility_exact(panel, W_nt)
    adm_cmp = o.check_admissibility_exact(panel, W_cmp)
    assert adm_nt["passed"] and adm_cmp["passed"], f"{label}: exact admissibility failed"

    W_nt_f = np.array([[float(x) for x in row] for row in W_nt], dtype=np.float64)
    W_cmp_f = np.array([[float(x) for x in row] for row in W_cmp], dtype=np.float64)
    adm_nt_f = o.check_admissibility_float(panel, W_nt_f)
    adm_cmp_f = o.check_admissibility_float(panel, W_cmp_f)
    assert adm_nt_f["passed"] and adm_cmp_f["passed"], f"{label}: float admissibility failed"

    cert_nt = o.exact_rational_bias_certificate(panel, W_nt, eps_frac, M_frac)
    cert_cmp = o.exact_rational_bias_certificate(panel, W_cmp, eps_frac, M_frac)
    assert cert_nt["passed"] and cert_cmp["passed"], f"{label}: exact bias cert failed"

    b_nt = cert_nt["primal_obj"]
    b_cmp = cert_cmp["primal_obj"]
    diff = b_cmp - b_nt
    strict_less = b_cmp < b_nt
    assert strict_less, f"{label}: expected {compare_est} < CS-NT, got {float(b_cmp)} vs {float(b_nt)}"

    return {
        "label": label,
        "T": T,
        "g": list(g),
        "p_exact": [str(x) for x in p_frac],
        "eps_exact": str(eps_frac),
        "M_exact": str(M_frac),
        "compare_estimator": compare_est,
        "cs_nt_bias_exact": str(b_nt),
        "cs_nt_bias_float": float(b_nt),
        "cmp_bias_exact": str(b_cmp),
        "cmp_bias_float": float(b_cmp),
        "diff_exact_float": float(diff),
        "exact_strict_inequality_holds": strict_less,
        "cs_nt_strong_duality_exact": cert_nt["strong_duality_ok"],
        "cmp_strong_duality_exact": cert_cmp["strong_duality_ok"],
        "passed": True,
    }


def verify_showcase_panel(
    label: str,
    T: int,
    g: tuple[int, ...],
    p_frac: tuple[Fraction, ...],
    eps_frac: Fraction,
    M_frac: Fraction,
    sigma: float,
    expect_sign_flip: bool = False,
) -> dict[str, Any]:
    panel = o.PanelSpec(T=T, g=g, p=p_frac)
    assert min(float(x) for x in p_frac) >= 0.05 - 1e-12, f"{label}: min share < 0.05"

    res = o.evaluate_all_estimators(panel, float(eps_frac), float(M_frac), sigma)
    opt_gap = abs(res["Minimax-MSE"]["optimality_gap"])
    assert opt_gap < 1e-8, f"{label}: Minimax-MSE optimality gap {opt_gap} >= 1e-8"

    est_exact_fns = {
        "CS-NT": o.weights_cs_nt_exact,
        "CS-NYT": o.weights_cs_nyt_exact,
        "BJS": o.weights_bjs_exact,
        "Minimax-Bias": o.weights_minimax_bias_exact,
    }
    exact_info: dict[str, Any] = {}
    exact_W: dict[str, list[list[Fraction]]] = {}
    bjs_delta_ex: list[list[Fraction]] = []

    for name, fn in est_exact_fns.items():
        Wx = fn(panel)
        exact_W[name] = Wx
        adm_ex = o.check_admissibility_exact(panel, Wx)
        assert adm_ex["passed"], f"{label}/{name}: exact admissibility failed"
        cert = o.exact_rational_bias_certificate(panel, Wx, eps_frac, M_frac)
        assert cert["passed"], f"{label}/{name}: exact bias cert failed"
        var_ex = o.variance_exact(panel, Wx)
        # Cross-check float LP bias against exact rational bias
        assert abs(res[name]["bias"] - float(cert["primal_obj"])) < 1e-9
        if name == "BJS":
            bjs_delta_ex = cert["delta"]
        exact_info[name] = {
            "exact_bias": str(cert["primal_obj"]),
            "bias_float": float(cert["primal_obj"]),
            "exact_var": str(var_ex),
            "var_float": float(var_ex),
            "rmse_float": res[name]["rmse"],
            "strong_duality_exact": cert["strong_duality_ok"],
        }

    # Check exact adversary sign-flip (true ATT = +1 under -delta*_BJS)
    d_adv_ex = [[-x for x in row] for row in bjs_delta_ex]
    d_adv_f = np.array([[float(x) for x in row] for row in d_adv_ex], dtype=np.float64)
    # Independently verify -delta*_BJS lies in Delta(eps, M) in exact Fraction
    for t in range(T):
        assert d_adv_ex[0][t] == Fraction(0)
    for c in range(1, panel.C + 1):
        for t in range(panel.g[c - 1]):
            assert abs(d_adv_ex[c][t]) <= eps_frac
        for t in range(1, T - 1):
            assert abs(d_adv_ex[c][t + 1] - 2 * d_adv_ex[c][t] + d_adv_ex[c][t - 1]) <= M_frac

    adv_ests: dict[str, Any] = {}
    for name in ("CS-NT", "CS-NYT", "BJS", "Minimax-Bias"):
        Wx = exact_W[name]
        b_ex = sum(Wx[c][t] * d_adv_ex[c][t] for c in range(panel.C + 1) for t in range(T))
        est_ex = Fraction(1) + b_ex
        adv_ests[name] = {"exact": str(est_ex), "float": float(est_ex)}
    est_mm = 1.0 + float(np.sum(res["Minimax-MSE"]["W"] * d_adv_f))
    adv_ests["Minimax-MSE"] = {"float": est_mm}

    if expect_sign_flip:
        assert Fraction(adv_ests["BJS"]["exact"]) < 0
        assert Fraction(adv_ests["CS-NT"]["exact"]) < 0
        assert Fraction(adv_ests["CS-NYT"]["exact"]) < 0
        assert est_mm > 0.0

    return {
        "label": label,
        "T": T,
        "g": list(g),
        "p_exact": [str(x) for x in p_frac],
        "min_share": min(float(x) for x in p_frac),
        "eps_exact": str(eps_frac),
        "M_exact": str(M_frac),
        "sigma": sigma,
        "estimators_exact": exact_info,
        "minimax_mse": {
            "bias_float": res["Minimax-MSE"]["bias"],
            "var_float": res["Minimax-MSE"]["var"],
            "rmse_float": res["Minimax-MSE"]["rmse"],
            "mse_lower_bound": res["Minimax-MSE"]["mse_lower_bound"],
            "optimality_gap": res["Minimax-MSE"]["optimality_gap"],
            "admissibility_passed": res["Minimax-MSE"]["admissibility"]["passed"],
        },
        "ratios": {
            "csnt_over_bjs_rmse": res["CS-NT"]["rmse"] / res["BJS"]["rmse"],
            "bjs_over_csnt_rmse": res["BJS"]["rmse"] / res["CS-NT"]["rmse"],
            "bjs_over_mm_mse_rmse": res["BJS"]["rmse"] / res["Minimax-MSE"]["rmse"],
        },
        "true_att_plus1_under_neg_bjs_adversary": adv_ests,
        "passed": True,
    }


def main() -> int:
    t0 = time.time()
    spec_path = SCRIPT_DIR / "SPEC.md"
    oracle_path = SCRIPT_DIR / "oracle.py"
    fig_path = SCRIPT_DIR / "fig_econ_004_showdown.png"

    immutable_hashes = {
        "SPEC.md": sha256_file(spec_path),
        "oracle.py": sha256_file(oracle_path),
    }

    # 1. Structural & Admissibility Battery (exact Fraction + <1e-11 float + BLUE check)
    structural_checks = []
    for T, g, p in [
        (3, (2,), (Fraction(1, 2), Fraction(1, 2))),
        (6, (2, 4), (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))),
        (8, (2, 4, 6), (Fraction(1, 10), Fraction(3, 10), Fraction(3, 10), Fraction(3, 10))),
    ]:
        panel = o.PanelSpec(T=T, g=g, p=p)
        # BJS == Minimax-MSE at eps=0, M=0 (BJS Theorem 1 BLUE check)
        W_bjs_f = o.weights_bjs_float(panel)
        mm0 = o.solve_minimax_mse(panel, 0.0, 0.0, 0.5)
        blue_diff = float(np.max(np.abs(W_bjs_f - mm0["W"])))
        assert blue_diff < 1e-11

        # Exact closed-form Minimax-Bias floor B_min(M) independent of eps
        W_mmb_ex = o.weights_minimax_bias_exact(panel)
        c_mmb_1 = o.exact_rational_bias_certificate(panel, W_mmb_ex, Fraction(1, 10), Fraction(1, 5))
        c_mmb_2 = o.exact_rational_bias_certificate(panel, W_mmb_ex, Fraction(10), Fraction(1, 5))
        assert c_mmb_1["primal_obj"] == c_mmb_2["primal_obj"]

        structural_checks.append({
            "T": T,
            "g": list(g),
            "blue_match_err": blue_diff,
            "mm_bias_eps_invariance_exact": str(c_mmb_1["primal_obj"]),
            "passed": True,
        })

    # 2. Theorem 1 Spot-Check (C=1 strict CS-NT < BJS exact-rational certification)
    c1_checks = []
    for T, g1, p0, M_f in [
        (3, 2, Fraction(1, 2), Fraction(1, 10)),
        (6, 4, Fraction(1, 5), Fraction(0)),
        (8, 5, Fraction(3, 10), Fraction(1, 2)),
    ]:
        panel = o.PanelSpec(T=T, g=(g1,), p=(p0, Fraction(1) - p0))
        c_nt = o.exact_rational_bias_certificate(panel, o.weights_cs_nt_exact(panel), Fraction(1), M_f)
        c_bjs = o.exact_rational_bias_certificate(panel, o.weights_bjs_exact(panel), Fraction(1), M_f)
        assert c_nt["primal_obj"] < c_bjs["primal_obj"]
        c1_checks.append({
            "T": T,
            "g": [g1],
            "M_exact": str(M_f),
            "cs_nt_exact": str(c_nt["primal_obj"]),
            "bjs_exact": str(c_bjs["primal_obj"]),
            "strict_csnt_lt_bjs": True,
        })

    # 3. Theorem 2 Exact-Rational Counterexamples (Disproof of WorstCaseBias(CS-NT) <= WorstCaseBias(BJS))
    counterexamples = [
        verify_counterexample_exact(
            "Compact C=3, T=80 BJS < CS-NT (M=0)",
            T=80,
            g=(2, 5, 14),
            p_frac=(Fraction(1, 10000), Fraction(7300, 10000), Fraction(1350, 10000), Fraction(1349, 10000)),
            eps_frac=Fraction(1),
            M_frac=Fraction(0),
            compare_est="BJS",
        ),
        verify_counterexample_exact(
            "Compact C=3, T=80 BJS < CS-NT (strictly positive M=1/2000)",
            T=80,
            g=(2, 5, 14),
            p_frac=(Fraction(1, 10000), Fraction(7300, 10000), Fraction(1350, 10000), Fraction(1349, 10000)),
            eps_frac=Fraction(1),
            M_frac=Fraction(1, 2000),
            compare_est="BJS",
        ),
        verify_counterexample_exact(
            "Clean percentage C=3, T=200 BJS < CS-NT (M=0)",
            T=200,
            g=(2, 8, 25),
            p_frac=(Fraction(1, 100), Fraction(78, 100), Fraction(11, 100), Fraction(10, 100)),
            eps_frac=Fraction(1),
            M_frac=Fraction(0),
            compare_est="BJS",
        ),
        verify_counterexample_exact(
            "Clean percentage C=3, T=200 BJS < CS-NT (strictly positive M=1/1000)",
            T=200,
            g=(2, 8, 25),
            p_frac=(Fraction(1, 100), Fraction(78, 100), Fraction(11, 100), Fraction(10, 100)),
            eps_frac=Fraction(1),
            M_frac=Fraction(1, 1000),
            compare_est="BJS",
        ),
        verify_counterexample_exact(
            "Minimal C=2, T=4 CS-NYT < CS-NT (M=10)",
            T=4,
            g=(2, 3),
            p_frac=(Fraction(1, 10), Fraction(9, 20), Fraction(9, 20)),
            eps_frac=Fraction(1),
            M_frac=Fraction(10),
            compare_est="CS-NYT",
        ),
    ]

    # 4. Applied-Realistic Showcase Panels (a), (b), (c) (min cohort share >= 0.05)
    showcases = {
        "panel_a_csnt_loses_to_bjs": verify_showcase_panel(
            "Panel (a): CS-NT loses sharply to BJS",
            T=14,
            g=(6, 9, 12),
            p_frac=(Fraction(1, 20), Fraction(10, 20), Fraction(5, 20), Fraction(4, 20)),
            eps_frac=Fraction(1, 50),
            M_frac=Fraction(1, 100),
            sigma=0.35,
        ),
        "panel_b_bjs_loses_to_csnt": verify_showcase_panel(
            "Panel (b): BJS loses sharply to CS-NT",
            T=10,
            g=(8, 9),
            p_frac=(Fraction(4, 10), Fraction(3, 10), Fraction(3, 10)),
            eps_frac=Fraction(1, 4),
            M_frac=Fraction(1, 50),
            sigma=0.04,
        ),
        "panel_c_flat_pretrend_sign_flip": verify_showcase_panel(
            "Panel (c): Visually flat pre-trend (|delta|<=0.05) flips sign of BJS/CS-NT/CS-NYT",
            T=14,
            g=(2, 5, 8),
            p_frac=(Fraction(1, 5), Fraction(2, 5), Fraction(1, 5), Fraction(1, 5)),
            eps_frac=Fraction(1, 20),
            M_frac=Fraction(3, 100),
            sigma=0.05,
            expect_sign_flip=True,
        ),
    }

    assert showcases["panel_a_csnt_loses_to_bjs"]["ratios"]["csnt_over_bjs_rmse"] > 2.0
    assert showcases["panel_b_bjs_loses_to_csnt"]["ratios"]["bjs_over_csnt_rmse"] > 2.0

    # 5. Figure verification
    assert fig_path.is_file() and fig_path.stat().st_size > 50_000, "Missing or invalid showdown PNG"
    fig_sha = sha256_file(fig_path)

    elapsed = time.time() - t0
    report = {
        "campaign": "ECON-004",
        "slug": "econ_004_did_minimax",
        "overall_status": "PASS",
        "exact_rational_verified": True,
        "conjecture_verdict": "DISPROVED_FOR_STAGGERED_C_GE_3__PROVED_FOR_C_EQ_1_AND_NONPOS_PREWEIGHTS",
        "elapsed_seconds": round(elapsed, 2),
        "immutable_hashes": immutable_hashes,
        "figure_sha256": fig_sha,
        "structural_checks": structural_checks,
        "theorem_1_c1_spot_checks": c1_checks,
        "theorem_2_exact_rational_counterexamples": counterexamples,
        "showcase_panels": showcases,
    }

    out_path = SCRIPT_DIR / "verification.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"[PASS] Campaign ECON-004 full exact-rational & numerical verification passed in {elapsed:.2f}s.")
    print(f"       Wrote {out_path}")
    for ce in counterexamples:
        print(
            f"       [EXACT CERT] {ce['label']}: "
            f"{ce['compare_estimator']}={ce['cmp_bias_float']:.6f} < CS-NT={ce['cs_nt_bias_float']:.6f} "
            f"(diff={ce['diff_exact_float']:+.6f})"
        )
    sf = showcases["panel_c_flat_pretrend_sign_flip"]["true_att_plus1_under_neg_bjs_adversary"]
    print(
        f"       [SIGN FLIP ] Panel (c) true ATT=+1 -> "
        f"BJS={sf['BJS']['exact']} ({sf['BJS']['float']:+.4f}), "
        f"CS-NYT={sf['CS-NYT']['exact']} ({sf['CS-NYT']['float']:+.4f}), "
        f"CS-NT={sf['CS-NT']['exact']} ({sf['CS-NT']['float']:+.4f}), "
        f"Minimax-MSE={sf['Minimax-MSE']['float']:+.4f}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
