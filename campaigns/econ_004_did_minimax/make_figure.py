#!/usr/bin/env python3
"""
Generate high-contrast, publication/Econ-Twitter-ready 2-panel flagship figure:
    campaigns/econ_004_did_minimax/fig_econ_004_showdown.png

Panel A: The Mechanism Behind Theorem 2 — exact-rational BJS pre-treatment weights
         on Cohort 3 (g_3 = 14) of Witness 1A showing the hidden strictly positive
         early pre-treatment weights vs. CS-NT's single -v spike at e = -1, with a
         concise summary of Theorem 1 (C=1 / non-positive pre-weights) vs. Theorem 2
         (exact-rational C=3 disproof, explicitly noting the small practical margin).

Panel B: The Certified 3-Regime Worst-Case RMSE Frontier across noise sigma in [0.01, 0.50]
         for CS-NT, CS-NYT, BJS, and Minimax-MSE on the clean 3-cohort panel
         (T=12, g=(4,7,10), p=(15%,35%,25%,25%), eps=0.05, M=0.02), shading the
         3 standard-estimator winner regimes (CS-NT -> CS-NYT -> BJS) with every
         Minimax-MSE point certified to 0 <= mse_upper - mse_lower < 1e-8.
"""

from __future__ import annotations

import os
import sys
import warnings
from fractions import Fraction
from pathlib import Path

os.environ.setdefault("MPLCONFIGDIR", "/tmp/mplconfig")
warnings.filterwarnings("ignore", category=RuntimeWarning)

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

import oracle as o  # noqa: E402


def main() -> None:
    # =========================================================================
    # Data for Panel A: Witness 1A (C=3, T=80, g=(2,5,14)) Cohort 3 pre-weights
    # =========================================================================
    w1a_panel = o.PanelSpec(
        T=80,
        g=(2, 5, 14),
        p=(Fraction(1, 10000), Fraction(7300, 10000), Fraction(1350, 10000), Fraction(1349, 10000)),
    )
    W_bjs_1a = o.weights_bjs_exact(w1a_panel)
    W_nt_1a = o.weights_cs_nt_exact(w1a_panel)
    g3 = w1a_panel.g[2]  # 14
    e_pre = np.arange(g3) - g3  # -14 .. -1
    bjs_pre = np.array([float(W_bjs_1a[3][t]) for t in range(g3)], dtype=np.float64)
    nt_pre = np.array([float(W_nt_1a[3][t]) for t in range(g3)], dtype=np.float64)

    # =========================================================================
    # Data for Panel B: Certified 3-Regime RMSE Frontier
    # =========================================================================
    fp = o.PanelSpec(
        T=12,
        g=(4, 7, 10),
        p=(Fraction(3, 20), Fraction(7, 20), Fraction(5, 20), Fraction(5, 20)),
    )
    eps, M = 0.05, 0.02

    # Exact fixed-estimator biases and variances on frontier panel
    fixed_W = {
        "CS-NT": o.weights_cs_nt_float(fp),
        "CS-NYT": o.weights_cs_nyt_float(fp),
        "BJS": o.weights_bjs_float(fp),
    }
    fixed_B = {k: o.worst_case_bias_lp(fp, W, eps, M)["bias"] for k, W in fixed_W.items()}
    fixed_V = {k: o.variance_float(fp, W) for k, W in fixed_W.items()}

    # Exact crossover sigmas between standard estimators:
    # B1^2 + sig^2 V1 = B2^2 + sig^2 V2 => sig = sqrt((B2^2 - B1^2) / (V1 - V2))
    sig_nt_nyt = float(np.sqrt((fixed_B["CS-NYT"] ** 2 - fixed_B["CS-NT"] ** 2) / (fixed_V["CS-NT"] - fixed_V["CS-NYT"])))
    sig_nyt_bjs = float(np.sqrt((fixed_B["BJS"] ** 2 - fixed_B["CS-NYT"] ** 2) / (fixed_V["CS-NYT"] - fixed_V["BJS"])))

    canonical_sigmas = [0.01, 0.02, 0.05, 0.08, 0.12, 0.18, 0.25, 0.35, 0.50]
    dense_sigmas = sorted(set(
        [round(float(s), 4) for s in np.linspace(0.01, 0.50, 50)]
        + canonical_sigmas
        + [round(sig_nt_nyt, 5), round(sig_nyt_bjs, 5)]
    ))

    rmse_nt = []
    rmse_nyt = []
    rmse_bjs = []
    rmse_mm = []
    max_gap = 0.0
    for sig in dense_sigmas:
        rmse_nt.append(float(np.sqrt(fixed_B["CS-NT"] ** 2 + (sig ** 2) * fixed_V["CS-NT"])))
        rmse_nyt.append(float(np.sqrt(fixed_B["CS-NYT"] ** 2 + (sig ** 2) * fixed_V["CS-NYT"])))
        rmse_bjs.append(float(np.sqrt(fixed_B["BJS"] ** 2 + (sig ** 2) * fixed_V["BJS"])))
        mm = o.solve_minimax_mse(fp, eps, M, sig)
        gap = float(mm["optimality_gap"])
        if not (0.0 <= gap < 1e-8):
            raise RuntimeError(f"Figure frontier point sigma={sig} failed 0 <= gap < 1e-8: {gap:.3e}")
        max_gap = max(max_gap, gap)
        rmse_mm.append(float(mm["rmse"]))

    # Extract canonical marker points
    idx_canon = [dense_sigmas.index(s) for s in canonical_sigmas]
    sig_c = [dense_sigmas[i] for i in idx_canon]
    mm_c = [rmse_mm[i] for i in idx_canon]
    nt_c = [rmse_nt[i] for i in idx_canon]
    nyt_c = [rmse_nyt[i] for i in idx_canon]
    bjs_c = [rmse_bjs[i] for i in idx_canon]

    # =========================================================================
    # Styling & Layout
    # =========================================================================
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 10.2,
        "axes.edgecolor": "#334155",
        "axes.linewidth": 1.0,
        "axes.labelcolor": "#0F172A",
        "xtick.color": "#334155",
        "ytick.color": "#334155",
        "text.color": "#0F172A",
    })

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(15.0, 6.6), dpi=300, gridspec_kw={"width_ratios": [1.05, 1.08]}
    )
    fig.patch.set_facecolor("#FFFFFF")

    # =========================================================================
    # PANEL A: Mechanism Behind Theorem 2 (Exact Pre-Treatment Weights)
    # =========================================================================
    ax1.set_facecolor("#FFFFFF")
    ax1.axhspan(0.0, 0.285, color="#F0FDFA", alpha=0.65, zorder=0)
    ax1.axhline(0.0, color="#0F172A", linewidth=1.3, zorder=2)

    # Bar plot: BJS positive vs negative pre-weights, plus CS-NT spike at e = -1
    pos_mask = bjs_pre > 0
    neg_mask = bjs_pre <= 0

    bar_w = 0.62
    ax1.bar(
        e_pre[pos_mask], bjs_pre[pos_mask], width=bar_w,
        color="#0D9488", edgecolor="#0F172A", linewidth=0.95, zorder=3,
        label="BJS pre-weight $> 0$ (implicit trend canceler)"
    )
    # Slight left offset at e=-1 so CS-NT spike sits cleanly next to BJS at e=-1
    e_bjs_neg = e_pre[neg_mask].astype(float)
    e_bjs_neg[-1] = -1.20
    w_bjs_neg = np.full(len(e_bjs_neg), bar_w)
    w_bjs_neg[-1] = 0.36
    ax1.bar(
        e_bjs_neg, bjs_pre[neg_mask], width=w_bjs_neg,
        color="#2563EB", edgecolor="#0F172A", linewidth=0.95, zorder=3,
        label="BJS pre-weight $< 0$"
    )
    ax1.bar(
        [-0.80], [nt_pre[-1]], width=0.36,
        color="#D97706", edgecolor="#0F172A", linewidth=0.95, zorder=4,
        label="CS-NT pre-weight ($-v_{3,\\bullet}$ at $e=-1$; $0$ for $e\\leq -2$)"
    )

    # Value callouts on the 3 BJS staircase levels & CS-NT spike
    ax1.text(-13.5, 0.233, "+0.224", ha="center", va="bottom", fontsize=8.8, fontweight="bold", color="#0F766E")
    ax1.text(-11.0, 0.041, "+0.032", ha="center", va="bottom", fontsize=8.5, fontweight="bold", color="#0F766E")
    ax1.text(-5.5, -0.084, "BJS: $-0.073$", ha="center", va="top", fontsize=8.5, fontweight="bold", color="#1D4ED8")
    ax1.annotate(
        "CS-NT:\n$-0.117$\nat $e=-1$",
        xy=(-0.80, -0.118), xytext=(-2.65, -0.148),
        fontsize=8.3, fontweight="bold", color="#B45309", ha="center", va="center",
        arrowprops=dict(arrowstyle="->", color="#B45309", lw=1.2, connectionstyle="arc3,rad=0.15"),
        zorder=6,
    )

    # Annotation explaining WHY early weights are positive
    ax1.annotate(
        "Hidden positive BJS pre-weights\n(Cohort 3 serves as control for\nCohorts 1 & 2 during $e \\in [-12, -1]$)",
        xy=(-13.0, 0.195), xytext=(-9.45, 0.235),
        fontsize=8.3, fontweight="bold", color="#0F766E", ha="left", va="center",
        arrowprops=dict(arrowstyle="->", color="#0F766E", lw=1.3, connectionstyle="arc3,rad=-0.12"),
        zorder=6,
    )

    # Concise Theorem 1 vs. Theorem 2 summary card in empty upper-right zone
    callout_txt = (
        "Theorem 1 (Non-Positive Pre-Weights & $C=1$):\n"
        "• Any estimator with $W_{c,t}\\leq 0$ on pre-periods has\n"
        "  bias $\\geq$ CS-NT. At $C=1$, BJS is uniform $<0 \\Rightarrow$ CS-NT $<$ BJS.\n\n"
        "Theorem 2 ($C=3$ Exact-Rational Disproof):\n"
        "• Positive early BJS weights cut Cohort 2+3 bias by $-0.757$,\n"
        "  beating Cohort 1's $+0.750$ penalty (Witness 1A, $T=80, M=0$):\n"
        "  BJS $62.3415 <$ CS-NT $62.3486$ (net $-0.0071$, $-0.011\\%$).\n"
        "• Theoretically decisive, but economically tiny margin."
    )
    ax1.text(
        -9.55, 0.105, callout_txt,
        ha="left", va="center", fontsize=7.9, color="#0F172A", linespacing=1.32,
        bbox=dict(boxstyle="round,pad=0.45", facecolor="#FFFFFF", edgecolor="#94A3B8", linewidth=1.0, alpha=0.96),
        zorder=5,
    )

    ax1.set_xlim(-14.75, -0.25)
    ax1.set_ylim(-0.195, 0.285)
    ax1.set_xticks(range(-14, 0, 2))
    ax1.set_xlabel("Event Time $e = t - g_3$ (Cohort 3 pre-periods, $g_3 = 14$)", fontsize=10.5, fontweight="bold", labelpad=7)
    ax1.set_ylabel("Exact Pre-Treatment Estimator Weight $W_{3,t}$", fontsize=10.5, fontweight="bold", labelpad=7)
    ax1.set_title("A. Mechanism Behind Theorem 2: Hidden Positive BJS Pre-Weights", fontsize=11.4, fontweight="bold", pad=12, loc="left")
    ax1.grid(axis="y", linestyle=":", alpha=0.45, color="#94A3B8")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="lower left", fontsize=8.0, frameon=True, facecolor="#FFFFFF", edgecolor="#CBD5E1")

    # =========================================================================
    # PANEL B: Certified 3-Regime Worst-Case RMSE Frontier
    # =========================================================================
    ax2.set_facecolor("#FFFFFF")

    # Shade the 3 standard-estimator winner regimes
    ax2.axvspan(0.01, sig_nt_nyt, color="#FEF3C7", alpha=0.55, zorder=0)
    ax2.axvspan(sig_nt_nyt, sig_nyt_bjs, color="#EDE9FE", alpha=0.55, zorder=0)
    ax2.axvspan(sig_nyt_bjs, 0.50, color="#DBEAFE", alpha=0.48, zorder=0)

    ax2.axvline(sig_nt_nyt, color="#92400E", linewidth=1.15, linestyle=":", alpha=0.85, zorder=1)
    ax2.axvline(sig_nyt_bjs, color="#5B21B6", linewidth=1.15, linestyle=":", alpha=0.85, zorder=1)

    # Regime header labels cleanly placed at the top
    ax2.text(
        0.5 * (0.01 + sig_nt_nyt), 1.245, "Regime 1\nCS-NT\n(best std)",
        ha="center", va="top", fontsize=8.2, fontweight="bold", color="#92400E",
    )
    ax2.text(
        0.5 * (sig_nt_nyt + sig_nyt_bjs), 1.245, "Regime 2\nCS-NYT\n(best std)",
        ha="center", va="top", fontsize=8.2, fontweight="bold", color="#5B21B6",
    )
    ax2.text(
        0.5 * (sig_nyt_bjs + 0.50), 1.245, "Regime 3: BJS Best Standard Estimator\n(within 0.5%–6.3% of Minimax-MSE at $\\sigma \\geq 0.18$)",
        ha="center", va="top", fontsize=8.3, fontweight="bold", color="#1E40AF",
    )

    # Crossover tick tags cleanly anchored near y=0.208
    ax2.text(sig_nt_nyt, 0.208, f"$\\sigma={sig_nt_nyt:.3f}$", ha="center", va="bottom",
             fontsize=7.6, color="#92400E", fontweight="bold",
             bbox=dict(boxstyle="round,pad=0.15", facecolor="#FFFFFF", edgecolor="none", alpha=0.88))
    ax2.text(sig_nyt_bjs, 0.208, f"$\\sigma={sig_nyt_bjs:.3f}$", ha="center", va="bottom",
             fontsize=7.6, color="#5B21B6", fontweight="bold",
             bbox=dict(boxstyle="round,pad=0.15", facecolor="#FFFFFF", edgecolor="none", alpha=0.88))

    # Plot curves + markers at the 9 verified canonical sigma grid points
    ax2.plot(dense_sigmas, rmse_nt, color="#D97706", linewidth=2.3, linestyle="--", zorder=3, label="CS-NT (Never-Treated / SA)")
    ax2.scatter(sig_c, nt_c, color="#D97706", s=26, zorder=4)

    ax2.plot(dense_sigmas, rmse_nyt, color="#7C3AED", linewidth=2.3, linestyle="-.", zorder=3, label="CS-NYT (Not-Yet-Treated)")
    ax2.scatter(sig_c, nyt_c, color="#7C3AED", s=26, zorder=4)

    ax2.plot(dense_sigmas, rmse_bjs, color="#2563EB", linewidth=2.4, linestyle="-", zorder=3, label="BJS (Imputation)")
    ax2.scatter(sig_c, bjs_c, color="#2563EB", s=26, zorder=4)

    ax2.plot(dense_sigmas, rmse_mm, color="#059669", linewidth=2.8, linestyle="-", zorder=5, label="Minimax-MSE (Certified Optimal)")
    ax2.scatter(sig_c, mm_c, color="#059669", edgecolor="#0F172A", linewidth=0.7, s=36, zorder=6)

    # Format max_gap in clean LaTeX scientific notation
    exp_g = int(np.floor(np.log10(max_gap))) if max_gap > 0 else -15
    mant_g = max_gap / (10.0 ** exp_g) if max_gap > 0 else 0.0
    gap_latex = f"{mant_g:.1f}\\times 10^{{{exp_g}}}"

    # Key quantitative annotations
    n_pts = len(dense_sigmas)
    ax2.annotate(
        "Minimax-MSE saves\n38.4% RMSE vs. CS-NT\nat $\\sigma = 0.01$",
        xy=(0.012, mm_c[0]), xytext=(0.095, 0.325),
        fontsize=8.3, fontweight="bold", color="#065F46", ha="left", va="center",
        bbox=dict(boxstyle="round,pad=0.32", facecolor="#ECFDF5", edgecolor="#10B981", linewidth=0.95),
        arrowprops=dict(arrowstyle="->", color="#065F46", lw=1.3, connectionstyle="arc3,rad=0.18"),
        zorder=7,
    )
    ax2.annotate(
        f"All {n_pts} frontier points\ncertified: $0 \\leq \\mathrm{{gap}} < 10^{{-8}}$\n(max gap $" + gap_latex + "$)",
        xy=(0.35, rmse_mm[dense_sigmas.index(0.35)]), xytext=(0.285, 0.375),
        fontsize=8.1, fontweight="bold", color="#0F172A", ha="left", va="center",
        bbox=dict(boxstyle="round,pad=0.32", facecolor="#FFFFFF", edgecolor="#94A3B8", linewidth=0.95),
        arrowprops=dict(arrowstyle="->", color="#334155", lw=1.2, connectionstyle="arc3,rad=0.15"),
        zorder=7,
    )

    ax2.set_xlim(0.0, 0.51)
    ax2.set_ylim(0.20, 1.28)
    ax2.set_xticks([0.01, 0.05, 0.10, 0.18, 0.25, 0.35, 0.50])
    ax2.set_xlabel("Effective Sampling Noise Scale $\\sigma$ (homoskedastic i.i.d. errors)", fontsize=10.5, fontweight="bold", labelpad=7)
    ax2.set_ylabel("Worst-Case RMSE under $\\Delta(\\varepsilon=0.05, M=0.02)$", fontsize=10.5, fontweight="bold", labelpad=7)
    ax2.set_title("B. Certified 3-Regime Worst-Case RMSE Frontier ($T=12, C=3$)", fontsize=11.4, fontweight="bold", pad=12, loc="left")
    ax2.grid(axis="y", linestyle=":", alpha=0.45, color="#94A3B8")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="upper left", bbox_to_anchor=(0.01, 0.855), fontsize=8.3, frameon=True, facecolor="#FFFFFF", edgecolor="#CBD5E1")

    # Suptitle & footer caption
    fig.suptitle(
        "Campaign ECON-004: Staggered-DiD Worst-Case Bias Mechanism & Certified Minimax-RMSE Frontier",
        fontsize=13.8, fontweight="bold", y=0.968, color="#0F172A"
    )
    fig.text(
        0.5, 0.010,
        "Panel A: Exact-rational (fractions.Fraction) Cohort 3 weights on Witness 1A (T=80, g=(2,5,14), p=(0.01%, 73%, 13.5%, 13.49%)). Note: M>0 witnesses (1B, 2B) depend on the unpinned |delta_pre|<=eps set.\n"
        "Panel B: Clean 3-cohort panel T=12, g=(4,7,10), p=(15%, 35%, 25%, 25%), pre-trend-bounded smoothness set |delta_pre|<=0.05, |Delta^2 delta|<=0.02 (homoskedastic i.i.d. errors; all 52 plotted points certified in verify.py).",
        ha="center", va="bottom", fontsize=7.8, color="#475569", style="italic", linespacing=1.35
    )

    fig.subplots_adjust(left=0.062, right=0.985, top=0.865, bottom=0.158, wspace=0.18)
    out_path = SCRIPT_DIR / "fig_econ_004_showdown.png"
    fig.savefig(out_path, dpi=300, facecolor="#FFFFFF", metadata={"Software": "matplotlib"})
    plt.close(fig)
    print(f"Saved referee-proof flagship figure to {out_path} ({n_pts} certified points, max gap = {max_gap:.2e}, crossovers = {sig_nt_nyt:.4f}, {sig_nyt_bjs:.4f})")


if __name__ == "__main__":
    main()
