#!/usr/bin/env python3
"""
Generate high-contrast, publication/X-ready 2-panel showdown chart:
    campaigns/econ_004_did_minimax/fig_econ_004_showdown.png

Left panel:  Visually flat adversary pre-trend (|delta| <= 0.05, 5% of true ATT=+1.0)
             passing standard pre-trend checks, followed by smooth post-treatment drift
             (|Delta^2 delta| <= 0.03).
Right panel: Post-treatment divergence & sign flip across BJS, CS-NYT, CS-NT, and
             Minimax-MSE (point estimate under the exact-rational adversary +/- 1 SD,
             plus worst-case RMSE comparison).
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
    # Showcase Panel (c): T=14, g=(2, 5, 8), p=(0.20, 0.40, 0.20, 0.20), eps=0.05, M=0.03, sigma=0.05
    T = 14
    g = (2, 5, 8)
    p = (Fraction(1, 5), Fraction(2, 5), Fraction(1, 5), Fraction(1, 5))
    eps_f, M_f = Fraction(1, 20), Fraction(3, 100)
    eps, M, sigma = float(eps_f), float(M_f), 0.05

    panel = o.PanelSpec(T=T, g=g, p=p)
    res = o.evaluate_all_estimators(panel, eps, M, sigma)

    # Exact-rational adversary (-delta*_BJS)
    W_bjs_ex = o.weights_bjs_exact(panel)
    cert_bjs = o.exact_rational_bias_certificate(panel, W_bjs_ex, eps_f, M_f)
    d_adv = np.array([[-float(x) for x in row] for row in cert_bjs["delta"]], dtype=np.float64)

    # Compute exact estimates when true ATT = +1.0 under d_adv
    order = ["BJS", "CS-NYT", "CS-NT", "Minimax-MSE"]
    labels = [
        "BJS\n(Imputation)",
        "CS-NYT\n(Not-Yet-Treated)",
        "CS-NT\n(Never-Treated / SA)",
        "Minimax-MSE\n(Optimal Linear)",
    ]
    ests = []
    sds = []
    rmses = []
    biases = []
    for k in order:
        W = res[k]["W"]
        ests.append(1.0 + float(np.sum(W * d_adv)))
        sds.append(sigma * float(np.sqrt(res[k]["var"])))
        rmses.append(res[k]["rmse"])
        biases.append(res[k]["bias"])

    # Styling
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 10.5,
        "axes.edgecolor": "#334155",
        "axes.linewidth": 1.0,
        "axes.labelcolor": "#0F172A",
        "xtick.color": "#334155",
        "ytick.color": "#334155",
        "text.color": "#0F172A",
    })

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(14.4, 6.4), dpi=300, gridspec_kw={"width_ratios": [1.18, 1.0]}
    )
    fig.patch.set_facecolor("#FFFFFF")

    # =========================================================================
    # LEFT PANEL: Visually Flat Pre-Trend & Smooth Post-Treatment Drift
    # =========================================================================
    ax1.set_facecolor("#FFFFFF")
    cohort_colors = ["#1D4ED8", "#0F766E", "#7C3AED"]
    cohort_names = [
        "Early cohort ($g_1=2$, 40%)",
        "Middle cohort ($g_2=5$, 20%)",
        "Late cohort ($g_3=8$, 20%)",
    ]
    cohort_markers = ["o", "s", "^"]

    # Highlight pre-treatment region and flat tolerance band
    ax1.axvspan(-8.4, -0.5, color="#F1F5F9", alpha=0.85, zorder=0)
    ax1.fill_between(
        [-8.4, -0.5], -eps, eps, color="#94A3B8", alpha=0.35, zorder=1,
        label=r"Pre-trend bound $|\delta_{c,t}| \leq 0.05$ (5% of ATT)"
    )
    ax1.axhline(0.0, color="#475569", linewidth=1.0, linestyle="-", alpha=0.7, zorder=2)
    ax1.axvline(-0.5, color="#0F172A", linewidth=1.4, linestyle="--", zorder=3)

    # Plot each cohort in event time e = t - g_c (restrict post display to e <= 8 for crisp readability,
    # while noting cohort 1 continues smoothly to e = +11)
    for c_idx in range(1, 4):
        gc = g[c_idx - 1]
        e_vals = np.arange(T) - gc
        y_vals = d_adv[c_idx, :]
        mask = e_vals <= 8
        ax1.plot(
            e_vals[mask], y_vals[mask],
            color=cohort_colors[c_idx - 1],
            marker=cohort_markers[c_idx - 1],
            markersize=4.8,
            linewidth=2.2,
            alpha=0.92,
            label=cohort_names[c_idx - 1],
            zorder=4,
        )

    # Labels & annotations on Left Panel
    ax1.text(
        -4.45, 0.30,
        "PRE-TREATMENT\nVisually flat inside $\\pm 0.05$\n(passes standard pre-trend checks)",
        ha="center", va="center", fontsize=9.2, fontweight="bold", color="#334155",
        bbox=dict(boxstyle="round,pad=0.38", facecolor="#FFFFFF", edgecolor="#CBD5E1", linewidth=1.0),
        zorder=6,
    )
    ax1.text(
        -0.3, 0.42,
        "Treatment\nstarts ($e=0$)",
        ha="left", va="top", fontsize=9.0, fontweight="bold", color="#0F172A",
    )
    ax1.annotate(
        "Smooth curvature\n$|\\Delta^2 \\delta_{c,t}| \\leq 0.03$\ncompounds post-treatment",
        xy=(4.0, d_adv[1, 6]), xytext=(2.8, -1.65),
        fontsize=9.0, fontweight="bold", color="#991B1B",
        ha="center",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#FEF2F2", edgecolor="#FCA5A5", linewidth=1.0),
        arrowprops=dict(arrowstyle="->", color="#991B1B", lw=1.4, connectionstyle="arc3,rad=-0.15"),
        zorder=6,
    )

    ax1.set_xlim(-8.4, 8.4)
    ax1.set_ylim(-2.15, 0.55)
    ax1.set_xticks(range(-8, 9, 2))
    ax1.set_xlabel("Event Time $e = t - g_c$ (periods relative to adoption)", fontsize=10.8, fontweight="bold", labelpad=7)
    ax1.set_ylabel(r"Parallel-Trends Violation $\delta_{c,t}$ (True ATT $= +1.00$)", fontsize=10.8, fontweight="bold", labelpad=7)
    ax1.set_title("A. Visually Flat Adversary Pre-Trend ($|\\delta_{c,t}| \\leq 0.05$, $|\\Delta^2 \\delta| \\leq 0.03$)",
                  fontsize=11.6, fontweight="bold", pad=12, loc="left")
    ax1.grid(axis="y", linestyle=":", alpha=0.5, color="#94A3B8")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="lower left", fontsize=8.5, frameon=True, facecolor="#FFFFFF", edgecolor="#CBD5E1")

    # Zoomed inset of the pre-period [-8, -1] to prove it stays strictly within +/- 0.05!
    axins = ax1.inset_axes([0.055, 0.275, 0.41, 0.27])
    axins.set_facecolor("#FFFFFF")
    axins.axhspan(-eps, eps, color="#CBD5E1", alpha=0.35, zorder=0)
    axins.axhline(0.0, color="#64748B", lw=0.8, zorder=1)
    axins.axhline(eps, color="#64748B", lw=0.8, ls="--", zorder=1)
    axins.axhline(-eps, color="#64748B", lw=0.8, ls="--", zorder=1)
    for c_idx in range(1, 4):
        gc = g[c_idx - 1]
        e_pre = np.arange(gc) - gc
        axins.plot(e_pre, d_adv[c_idx, :gc], color=cohort_colors[c_idx - 1],
                   marker=cohort_markers[c_idx - 1], ms=3.5, lw=1.6, zorder=3)
    axins.set_xlim(-8.3, -0.7)
    axins.set_ylim(-0.075, 0.075)
    axins.set_yticks([-0.05, 0.0, 0.05])
    axins.set_xticks([-8, -5, -2])
    axins.tick_params(labelsize=7.5)
    axins.set_title("Pre-period zoom ($\\pm 0.05$ band)", fontsize=7.8, fontweight="bold", pad=3)
    for sp in axins.spines.values():
        sp.set_edgecolor("#64748B")
        sp.set_linewidth(0.9)

    # =========================================================================
    # RIGHT PANEL: Post-Treatment Divergence & Sign Flip
    # =========================================================================
    ax2.set_facecolor("#FFFFFF")
    x_pos = np.arange(len(order))
    bar_colors = ["#DC2626", "#EA580C", "#D97706", "#059669"]

    # Wrong-sign danger shading below zero
    ax2.axhspan(-0.68, 0.0, color="#FEE2E2", alpha=0.55, zorder=0)
    ax2.axhline(0.0, color="#991B1B", linewidth=1.6, linestyle="-", zorder=2)
    ax2.axhline(1.0, color="#047857", linewidth=2.0, linestyle="--", zorder=2)

    ax2.bar(
        x_pos, ests, width=0.55, color=bar_colors, edgecolor="#0F172A",
        linewidth=1.1, alpha=0.92, zorder=3
    )
    # +/- 1 SD sampling error bars at sigma = 0.05
    ax2.errorbar(
        x_pos, ests, yerr=sds, fmt="none", ecolor="#0F172A", elinewidth=1.6,
        capsize=5, capthick=1.6, zorder=4
    )

    # Annotations for reference lines
    ax2.text(
        -0.46, 0.96, "True Overall ATT = +1.00", ha="left", va="top",
        fontsize=9.6, fontweight="bold", color="#047857",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#ECFDF5", edgecolor="none", alpha=0.85),
        zorder=5,
    )
    ax2.text(
        -0.46, -0.64, "WRONG-SIGN REGION (Estimated ATT < 0)", ha="left", va="bottom",
        fontsize=8.6, fontweight="bold", color="#991B1B"
    )

    # Crisp numeric labels + Worst-Case RMSE badges cleanly placed in header band above y=1.0
    for i, (est, sd, rmse) in enumerate(zip(ests, sds, rmses)):
        if est < 0:
            y_lbl = est - sd - 0.032
            va_lbl = "top"
            txt_col = "#991B1B"
            sign_tag = "SIGN FLIP"
        else:
            y_lbl = est + sd + 0.038
            va_lbl = "bottom"
            txt_col = "#065F46"
            sign_tag = "SIGN KEPT"

        ax2.text(
            i, y_lbl, f"{est:+.3f}\n({sign_tag})",
            ha="center", va=va_lbl, fontsize=9.2, fontweight="bold", color=txt_col, zorder=5
        )
        ax2.text(
            i, 1.18, f"WC-RMSE\n{rmse:.3f}",
            ha="center", va="center", fontsize=8.5, fontweight="bold",
            color="#0F172A" if i < 3 else "#065F46",
            bbox=dict(
                boxstyle="round,pad=0.32",
                facecolor="#F8FAFC" if i < 3 else "#ECFDF5",
                edgecolor="#94A3B8" if i < 3 else "#10B981",
                linewidth=1.1,
            ),
            zorder=5,
        )

    ax2.set_xlim(-0.55, 3.55)
    ax2.set_ylim(-0.68, 1.34)
    ax2.set_yticks([-0.6, -0.4, -0.2, 0.0, 0.2, 0.4, 0.6, 0.8, 1.0, 1.2])
    ax2.set_xticks(x_pos)
    ax2.set_xticklabels(labels, fontsize=9.3, fontweight="bold")
    ax2.set_ylabel("Estimated Overall ATT (with $\\pm 1$ SD bars at $\\sigma=0.05$)", fontsize=10.8, fontweight="bold", labelpad=7)
    ax2.set_title("B. Post-Treatment Divergence & Sign Flip Across Modern DiD",
                  fontsize=11.6, fontweight="bold", pad=12, loc="left")
    ax2.grid(axis="y", linestyle=":", alpha=0.5, color="#94A3B8")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    # Suptitle & footer caption
    fig.suptitle(
        "Campaign ECON-004: Visually Flat Pre-Trends Flip Modern Staggered-DiD Signs",
        fontsize=14.2, fontweight="bold", y=0.965, color="#0F172A"
    )
    fig.text(
        0.5, 0.015,
        "Balanced staggered panel: T = 14 periods, cohorts g = (2, 5, 8), shares p = (0.20, 0.40, 0.20, 0.20), "
        "symmetric Rambachan-Roth bounds eps = 0.05, M = 0.03, sigma = 0.05. Exact-rational adversary certified in fractions.Fraction.",
        ha="center", va="bottom", fontsize=8.7, color="#475569", style="italic"
    )

    fig.subplots_adjust(left=0.065, right=0.985, top=0.865, bottom=0.125, wspace=0.18)
    out_path = SCRIPT_DIR / "fig_econ_004_showdown.png"
    fig.savefig(out_path, dpi=300, facecolor="#FFFFFF")
    plt.close(fig)
    print(f"Saved publication figure to {out_path}")


if __name__ == "__main__":
    main()
