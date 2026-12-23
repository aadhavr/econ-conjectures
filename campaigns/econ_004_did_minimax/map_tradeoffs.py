#!/usr/bin/env python3
"""
Map the exact Worst-Case RMSE tradeoff between CS-NT, CS-NYT, BJS,
Minimax-Bias, and Minimax-MSE across applied-realistic staggered panels
(min cohort share >= 0.05), and certify Showcase Panels (a), (b), and (c).
"""

from __future__ import annotations

import json
import sys
import warnings
from fractions import Fraction
from pathlib import Path

import numpy as np

warnings.filterwarnings("ignore", category=RuntimeWarning)

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

import oracle as o  # noqa: E402


def analyze_showcase(
    name: str,
    T: int,
    g: tuple[int, ...],
    p_frac: tuple[Fraction, ...],
    eps_frac: Fraction,
    M_frac: Fraction,
    sigma: float,
) -> dict:
    panel = o.PanelSpec(T=T, g=g, p=p_frac)
    if min(float(x) for x in p_frac) < 0.05 - 1e-12:
        raise RuntimeError("Violates min cohort share >= 0.05")

    res = o.evaluate_all_estimators(panel, float(eps_frac), float(M_frac), sigma)
    gap = float(res["Minimax-MSE"]["optimality_gap"])
    if not (0.0 <= gap < 1e-8):
        raise RuntimeError(f"{name}: Minimax-MSE one-sided gap failed: {gap:.3e}")

    # Exact-rational certificates for CS-NT, CS-NYT, BJS, Minimax-Bias
    exact_weights = {
        "CS-NT": o.weights_cs_nt_exact(panel),
        "CS-NYT": o.weights_cs_nyt_exact(panel),
        "BJS": o.weights_bjs_exact(panel),
        "Minimax-Bias": o.weights_minimax_bias_exact(panel),
    }
    exact_certs = {}
    for est_name, W_ex in exact_weights.items():
        adm_ex = o.check_admissibility_exact(panel, W_ex)
        if not adm_ex["passed"]:
            raise RuntimeError(f"{name}/{est_name} failed exact admissibility")
        cert = o.exact_rational_bias_certificate(panel, W_ex, eps_frac, M_frac)
        if not cert["passed"]:
            raise RuntimeError(f"{name}/{est_name} failed exact bias cert")
        var_ex = o.variance_exact(panel, W_ex)
        exact_certs[est_name] = {
            "exact_bias_str": str(cert["primal_obj"]),
            "exact_bias_float": float(cert["primal_obj"]),
            "exact_var_str": str(var_ex),
            "exact_var_float": float(var_ex),
            "delta_exact": [[str(x) for x in row] for row in cert["delta"]],
        }

    # Evaluate all estimators on the exact negative BJS adversary (-delta*_BJS) when true ATT = +1
    d_adv_ex = [[-Fraction(s) for s in row] for row in exact_certs["BJS"]["delta_exact"]]
    d_adv_f = np.array([[float(x) for x in row] for row in d_adv_ex], dtype=np.float64)

    sign_flip_eval = {}
    for est_name in ("CS-NT", "CS-NYT", "BJS", "Minimax-Bias"):
        W_ex = exact_weights[est_name]
        bias_ex = sum(W_ex[c][t] * d_adv_ex[c][t] for c in range(panel.C + 1) for t in range(T))
        est_ex = Fraction(1) + bias_ex
        sign_flip_eval[est_name] = {
            "exact_str": str(est_ex),
            "float": float(est_ex),
        }
    est_mm = 1.0 + float(np.sum(res["Minimax-MSE"]["W"] * d_adv_f))
    sign_flip_eval["Minimax-MSE"] = {"float": est_mm}

    summary = {
        "name": name,
        "T": T,
        "g": list(g),
        "p_str": [str(x) for x in p_frac],
        "p_float": [float(x) for x in p_frac],
        "min_share": min(float(x) for x in p_frac),
        "eps_str": str(eps_frac),
        "M_str": str(M_frac),
        "sigma": sigma,
        "estimators": {},
        "ratios": {
            "csnt_over_bjs_rmse": res["CS-NT"]["rmse"] / res["BJS"]["rmse"],
            "bjs_over_csnt_rmse": res["BJS"]["rmse"] / res["CS-NT"]["rmse"],
            "bjs_over_mm_mse_rmse": res["BJS"]["rmse"] / res["Minimax-MSE"]["rmse"],
            "csnt_over_mm_mse_rmse": res["CS-NT"]["rmse"] / res["Minimax-MSE"]["rmse"],
        },
        "true_att_plus1_under_neg_bjs_adversary": sign_flip_eval,
        "bjs_adversary_neg_float": d_adv_f.tolist(),
    }
    for est_name in ("CS-NT", "CS-NYT", "BJS", "Minimax-Bias", "Minimax-MSE"):
        d = res[est_name]
        entry = {
            "bias": d["bias"],
            "var": d["var"],
            "sd": sigma * float(np.sqrt(d["var"])),
            "rmse": d["rmse"],
            "admissibility_max_err": max(
                d["admissibility"]["max_cohort_fe_err"],
                d["admissibility"]["max_time_fe_err"],
                d["admissibility"]["max_att_weight_err"],
                d["admissibility"]["max_randomized_dgp_err"],
            ),
        }
        if est_name in exact_certs:
            entry["exact_bias_str"] = exact_certs[est_name]["exact_bias_str"]
            entry["exact_var_str"] = exact_certs[est_name]["exact_var_str"]
        if est_name == "Minimax-MSE":
            entry["optimality_gap"] = d["optimality_gap"]
            entry["mse_lower_bound"] = d["mse_lower_bound"]
        summary["estimators"][est_name] = entry
    return summary


def map_rmse_frontier() -> list[dict]:
    """Sweep sigma across a clean applied panel (T=12, g=(4,7,10), p=(0.15,0.35,0.25,0.25)) at eps=0.05, M=0.02."""
    panel = o.PanelSpec(
        T=12,
        g=(4, 7, 10),
        p=(Fraction(3, 20), Fraction(7, 20), Fraction(5, 20), Fraction(5, 20)),
    )
    eps, M = 0.05, 0.02
    rows = []
    for sigma in [0.01, 0.02, 0.05, 0.08, 0.12, 0.18, 0.25, 0.35, 0.50]:
        res = o.evaluate_all_estimators(panel, eps, M, sigma)
        gap = float(res["Minimax-MSE"]["optimality_gap"])
        if not (0.0 <= gap < 1e-8):
            raise RuntimeError(f"Frontier sigma={sigma}: one-sided gap failed: {gap:.3e}")
        winner_std = min(("CS-NT", "CS-NYT", "BJS"), key=lambda k: res[k]["rmse"])
        rows.append({
            "sigma": sigma,
            "rmse_csnt": res["CS-NT"]["rmse"],
            "rmse_csnyt": res["CS-NYT"]["rmse"],
            "rmse_bjs": res["BJS"]["rmse"],
            "rmse_mm_bias": res["Minimax-Bias"]["rmse"],
            "rmse_mm_mse": res["Minimax-MSE"]["rmse"],
            "mm_opt_gap": res["Minimax-MSE"]["optimality_gap"],
            "best_standard": winner_std,
            "mm_savings_vs_best_std_pct": 100.0 * (1.0 - res["Minimax-MSE"]["rmse"] / res[winner_std]["rmse"]),
        })
    return rows


def main() -> None:
    showcases = {
        "panel_a_csnt_loses_to_bjs": analyze_showcase(
            "Panel (a): CS-NT loses sharply to BJS (small never-treated share, noisy panel)",
            T=14,
            g=(6, 9, 12),
            p_frac=(Fraction(1, 20), Fraction(10, 20), Fraction(5, 20), Fraction(4, 20)),
            eps_frac=Fraction(1, 50),
            M_frac=Fraction(1, 100),
            sigma=0.35,
        ),
        "panel_b_bjs_loses_to_csnt": analyze_showcase(
            "Panel (b): BJS loses sharply to CS-NT (long pre-period, short post-horizon, low noise)",
            T=10,
            g=(8, 9),
            p_frac=(Fraction(4, 10), Fraction(3, 10), Fraction(3, 10)),
            eps_frac=Fraction(1, 4),
            M_frac=Fraction(1, 50),
            sigma=0.04,
        ),
        "panel_c_bounded_pretrend_sign_flip": analyze_showcase(
            "Panel (c): Bounded pre-trend (|delta_pre|<=0.05) with compounding post-drift (max |delta|=3.59) flips sign of BJS/CS-NT/CS-NYT when true ATT=+1",
            T=14,
            g=(2, 5, 8),
            p_frac=(Fraction(1, 5), Fraction(2, 5), Fraction(1, 5), Fraction(1, 5)),
            eps_frac=Fraction(1, 20),
            M_frac=Fraction(3, 100),
            sigma=0.05,
        ),
    }

    frontier = map_rmse_frontier()

    for key, sc in showcases.items():
        print(f"\n=== {sc['name']} ===")
        for est, d in sc["estimators"].items():
            extra = f" | gap={d['optimality_gap']:+.2e}" if "optimality_gap" in d else ""
            ex_b = f" (exact {d['exact_bias_str']})" if "exact_bias_str" in d else ""
            print(f"  {est:13s}: Bias={d['bias']:.4f}{ex_b:22s} | SD={d['sd']:.4f} | RMSE={d['rmse']:.4f}{extra}")
        print(f"  CS-NT/BJS RMSE={sc['ratios']['csnt_over_bjs_rmse']:.3f}x | BJS/CS-NT RMSE={sc['ratios']['bjs_over_csnt_rmse']:.3f}x | BJS/MM-MSE={sc['ratios']['bjs_over_mm_mse_rmse']:.3f}x")
        sf = sc["true_att_plus1_under_neg_bjs_adversary"]
        print("  True ATT=+1 under -delta*_BJS:", {k: round(v["float"], 4) for k, v in sf.items()})

    print("\n=== RMSE Tradeoff Frontier (T=12, g=(4,7,10), p=(0.15,0.35,0.25,0.25), eps=0.05, M=0.02) ===")
    print("  sigma |  CS-NT  | CS-NYT  |   BJS   | MM-MSE  | BestStd | MM-MSE Savings")
    for r in frontier:
        print(
            f"  {r['sigma']:5.2f} | {r['rmse_csnt']:7.4f} | {r['rmse_csnyt']:7.4f} | "
            f"{r['rmse_bjs']:7.4f} | {r['rmse_mm_mse']:7.4f} | {r['best_standard']:7s} | "
            f"{r['mm_savings_vs_best_std_pct']:5.1f}%"
        )

    out_path = SCRIPT_DIR / "tradeoff_summary.json"
    out_path.write_text(json.dumps({"showcases": showcases, "frontier": frontier}, indent=2), encoding="utf-8")
    print(f"\nSaved tradeoff summary to {out_path}")


if __name__ == "__main__":
    main()
