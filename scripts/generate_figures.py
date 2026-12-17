"""Generate three publication-grade vector PDF figures for ARR-2026-7APPCT8GM198ERNP v2."""

from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


REPO_ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = REPO_ROOT / "figures"

plt.rcParams.update(
    {
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    }
)


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), dpi=300)

    # Panel (a): 4-site chain Green's matrix decay & weighted Dobrushin envelope
    j = np.array([0, 1, 2, 3])
    D0 = np.array([63 / 55, 24 / 55, 9 / 55, 3 / 55])
    r = 4 / 3
    alpha_r = 8 / 9
    env_r = (1 / (1 - alpha_r)) * (r ** (-j))
    r_tight = 1.15
    alpha_tight = (2 / 3) * r_tight
    env_tight = (1 / (1 - alpha_tight)) * (r_tight ** (-j))

    ax1.semilogy(j, env_r, "--s", color="#D55E00", lw=1.6, ms=5,
                 label=r"Weighted Dobrushin bound ($r=4/3,\ \alpha_r=8/9$)")
    ax1.semilogy(j, env_tight, ":^", color="#009E73", lw=1.5, ms=5,
                 label=r"Weighted bound ($r=23/20,\ \alpha_r=23/30$)")
    ax1.semilogy(j, D0, "-o", color="#0072B2", lw=2.1, ms=6.5,
                 label=r"Exact Green entry $D_{0,j} = (I-C)^{-1}_{0,j}$")

    frac_labels = ["63/55", "24/55", "9/55", "3/55"]
    offsets = [(6, -13), (6, -13), (6, -13), (-34, -14)]
    for x, y, lbl, (dx, dy) in zip(j, D0, frac_labels, offsets):
        ax1.annotate(lbl, (x, y), xytext=(dx, dy), textcoords="offset points",
                     fontsize=8.2, color="#0072B2", fontweight="bold")

    ax1.set_xticks(j)
    ax1.set_xlabel(r"Site separation $j = \mathrm{dist}(0, j)$")
    ax1.set_ylabel(r"Green's matrix entry / bound (log scale)")
    ax1.set_title(r"(a) Exact 4-site chain $D = (I-C)^{-1}$ ($c=1/3$)")
    ax1.grid(True, which="both", alpha=0.25, ls=":")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Panel (b): Multi-scale Cesi product envelope
    m_vals = np.arange(0, 13)
    eps0 = 0.1
    q = 0.5
    prod_geom = [1.0]
    prod_dbl = [1.0]
    for k in range(12):
        ek_g = eps0 * (q ** k)
        prod_geom.append(prod_geom[-1] * (1 + ek_g) / (1 - ek_g))
        ek_d = eps0 * ((1.5) ** (-(2 ** k)))
        prod_dbl.append(prod_dbl[-1] * (1 + ek_d) / (1 - ek_d))

    ax2.plot(m_vals, prod_geom, "-o", color="#0072B2", lw=2.0, ms=4.8,
             label=r"Geometric schedule $\varepsilon_k = \frac{1}{10} 2^{-k}$")
    ax2.plot(m_vals, prod_dbl, "-s", color="#009E73", lw=1.9, ms=4.5,
             label=r"Doubling-scale $\varepsilon_k = \frac{1}{10}(3/2)^{-2^k}$")
    ax2.axhline(5 / 3, color="#D55E00", ls="--", lw=1.7,
                label=r"Weierstrass uniform ceiling $(1 - 2\varepsilon_0/(1-q))^{-1} = 5/3$")
    ax2.fill_between(m_vals, prod_geom, 5 / 3, color="#D55E00", alpha=0.08)

    ax2.set_xlabel(r"Number of coarse-graining scales $m$")
    ax2.set_ylabel(r"Cumulative degradation $\prod_{k=0}^{m-1} C_{\mathrm{mix}}(\varepsilon_k)$")
    ax2.set_title(r"(b) Uniform-in-volume Cesi multi-scale induction")
    ax2.set_ylim(0.95, 1.78)
    ax2.grid(True, alpha=0.25, ls=":")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(FIG_DIR / "fig1_dobrushin_ssm_block_induction.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), dpi=300)

    # Panel (a): Degree-parity Dobrushin curves & Bethe-tree regimes
    t = np.linspace(0.0, 0.92, 400)
    a2 = 2 * t / (1 + t ** 2)
    a3 = 3 * t
    a4 = 4 * t / (1 + t ** 2)

    ax1.plot(t, a2, "-", color="#009E73", lw=2.0, label=r"$\Delta=2$ (1D): $2t/(1+t^2) < 1$")
    ax1.plot(t, a3, "-", color="#0072B2", lw=2.1, label=r"$\Delta=3$ (Bethe): $3t$ (crosses at $t=1/3$)")
    ax1.plot(t, a4, "-", color="#CC79A7", lw=2.0, label=r"$\Delta=4$ ($\mathbb{Z}^2$): $4t/(1+t^2)$")
    ax1.axhline(1.0, color="#222222", ls="--", lw=1.2, label=r"Dobrushin threshold $\alpha_{\mathrm{Dob}}=1$")

    ax1.axvspan(0.0, 1 / 3, color="#0072B2", alpha=0.07)
    ax1.axvspan(1 / 3, 0.5, color="#E69F00", alpha=0.10)
    ax1.axvspan(0.5, 0.92, color="#D55E00", alpha=0.08)
    ax1.axvline(1 / 3, color="#0072B2", ls=":", lw=1.2)
    ax1.axvline(0.5, color="#D55E00", ls=":", lw=1.3)
    ax1.plot([5 / 8], [3 * 5 / 8], "o", color="#D55E00", ms=6.5, zorder=5)
    ax1.annotate(r"Witness $t=5/8$", (5 / 8, 15 / 8), xytext=(-10, 12),
                 textcoords="offset points", fontsize=8.3, color="#D55E00", fontweight="bold")
    ax1.text(0.16, 2.55, "Dobrushin\nUnique", ha="center", fontsize=7.8, color="#005587")
    ax1.text(0.415, 2.55, "WSM\nonly", ha="center", fontsize=7.8, color="#996600")
    ax1.text(0.71, 2.55, "Phase\nCoexistence", ha="center", fontsize=7.8, color="#A84300")

    ax1.set_xlim(0.0, 0.92)
    ax1.set_ylim(0.0, 2.95)
    ax1.set_xlabel(r"Coupling parameter $t = \tanh(\beta)$")
    ax1.set_ylabel(r"Exact Dobrushin coefficient $\alpha_{\mathrm{Dob}}(t)$")
    ax1.set_title(r"(a) Degree-parity Dobrushin thresholds ($\Delta = 2, 3, 4$)")
    ax1.grid(True, alpha=0.25, ls=":")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.6)

    # Panel (b): WSM vs SSM separation on decorated Bethe tree T_L^{ext} at t = 5/8
    t_val = 5 / 8
    u_val = 80 / 89
    Ls = np.arange(1, 13)
    mp_unp, mm_unp = 1.0, -1.0
    mp_pin = 1.0
    wsm_diff = []
    ssm_tv = []
    bound_4 = []
    for L in Ls:
        def h_step(m: float) -> float:
            return (u_val * (1 + t_val ** 2 * m ** 2) + 2 * t_val * m) / (
                (1 + t_val ** 2 * m ** 2) + 2 * u_val * t_val * m
            )

        mp_unp = h_step(mp_unp)
        mm_unp = h_step(mm_unp)
        mp_pin = (2 * t_val * mp_pin) / (1 + t_val ** 2 * mp_pin ** 2)
        wsm_diff.append(abs(mp_unp - mm_unp))
        ssm_tv.append(mp_pin)
        bound_4.append(4.0 ** (-(L - 1)))

    ax2.semilogy(Ls, ssm_tv, "-s", color="#D55E00", lw=2.1, ms=5.5,
                 label=r"Pinned sub-volume $\mathrm{TV}_L^{\mathrm{pin}} \geq 4/5$ (SSM fails)")
    ax2.axhline(4 / 5, color="#D55E00", ls=":", lw=1.3, label=r"Exact fixed point $m_* = 4/5$")
    ax2.semilogy(Ls, bound_4, "--", color="#555555", lw=1.5,
                 label=r"Rigorous WSM envelope $4^{-(L-1)}$")
    ax2.semilogy(Ls, wsm_diff, "-o", color="#0072B2", lw=2.0, ms=5.2,
                 label=r"Unpinned $T_L^{\mathrm{ext}}$: $|m_L^+ - m_L^-|$ (WSM holds)")

    ax2.set_xticks(Ls)
    ax2.set_xlabel(r"Tree depth $L$")
    ax2.set_ylabel(r"Root boundary sensitivity (log scale)")
    ax2.set_title(r"(b) Exact WSM vs. SSM separation at $t = 5/8$")
    ax2.set_ylim(1e-8, 2.5)
    ax2.grid(True, which="both", alpha=0.25, ls=":")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.6)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(FIG_DIR / "fig2_wsm_vs_ssm_bethe_separation.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), dpi=300)

    # Panel (a): Z_2 gauge midpoint holonomy shift vs separation M
    Ms = np.arange(1, 21)
    shift_t06 = (2 * (0.6 ** Ms)) / (1 + (0.6 ** (2 * Ms)))
    shift_t08 = (2 * (0.8 ** Ms)) / (1 + (0.8 ** (2 * Ms)))
    tM = 1.0 - 1.0 / (2.0 * Ms)
    shift_weak = (2 * (tM ** Ms)) / (1 + (tM ** (2 * Ms)))
    shift_harm = np.full_like(Ms, 0.5, dtype=float)

    ax1.plot(Ms, shift_weak, "-o", color="#D55E00", lw=2.1, ms=4.8,
             label=r"Weak coupling $t_M = 1 - \frac{1}{2M}$ ($\geq 4/5$ $\forall M$)")
    ax1.axhline(0.8, color="#D55E00", ls=":", lw=1.3, label=r"Uniform lower floor $4/5$")
    ax1.plot(Ms, shift_harm, "--s", color="#CC79A7", lw=1.8, ms=4.2,
             label=r"Non-compact harmonic plateau ($1/2$ $\forall M$)")
    ax1.plot(Ms, shift_t08, "-^", color="#0072B2", lw=1.7, ms=4.3,
             label=r"Fixed coupling $t = 4/5$ (exponential decay)")
    ax1.plot(Ms, shift_t06, "-v", color="#009E73", lw=1.7, ms=4.3,
             label=r"Fixed coupling $t = 3/5$ (exponential decay)")

    ax1.set_xlabel(r"Midpoint separation $M = L / 2$")
    ax1.set_ylabel(r"Midpoint holonomy shift $\langle v_M \rangle_{2M}^+ - \langle v_M \rangle_{2M}^-$")
    ax1.set_title(r"(a) Gauge-holonomy & non-compact midpoint obstructions")
    ax1.set_ylim(-0.03, 1.05)
    ax1.grid(True, alpha=0.25, ls=":")
    ax1.legend(loc="center right", frameon=True, framealpha=0.92, fontsize=7.5)

    # Panel (b): Exact single-plaquette shift Delta_L(t) = 2 t^{L-1}(1-t^2)/(1-t^{2L})
    t_grid = np.linspace(0.0, 0.999, 500)
    colors = ["#0072B2", "#009E73", "#E69F00", "#CC79A7", "#D55E00"]
    for L, col in zip([2, 4, 6, 8, 12], colors):
        delta = (2 * (t_grid ** (L - 1)) * (1 - t_grid ** 2)) / (1 - t_grid ** (2 * L))
        ax2.plot(t_grid, delta, lw=1.9, color=col,
                 label=rf"$L = {L}$ ($\lim_{{t\to 1^-}} \Delta_L = 2/{L}$)")

    ax2.set_xlabel(r"Coupling parameter $t = \tanh(\beta)$")
    ax2.set_ylabel(r"Plaquette shift $\Delta_L(t) = \langle P_0 \rangle_L^+ - \langle P_0 \rangle_L^-$")
    ax2.set_title(r"(b) Exact $\mathbb{Z}_2$ ladder plaquette sensitivity $\Delta_L(t)$")
    ax2.set_xlim(0.0, 1.01)
    ax2.set_ylim(-0.02, 1.05)
    ax2.grid(True, alpha=0.25, ls=":")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.8)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(FIG_DIR / "fig3_gauge_holonomy_and_v1_obstructions.pdf", bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 vector PDF figures in", FIG_DIR)


if __name__ == "__main__":
    main()
