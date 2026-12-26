"""Generate Figure 2: Alon closed-form orbits vs balanced zero & punctured-grid Lagrange mechanism."""

from math import comb
from pathlib import Path
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
import numpy as np


def main() -> None:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "mathtext.fontset": "stix",
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.0, 3.7), gridspec_kw={"width_ratios": [1.08, 1.0]})

    # Left panel: normalized top-form coefficients |[x^{4k+2} y^{4k+2}]| / C(2k, k)
    ks = np.arange(0, 11)
    y_e1 = np.ones_like(ks, dtype=float)
    y_fg = np.array([comb(2 * k + 1, k) / comb(2 * k, k) for k in ks])
    y_2e = 2.0 * np.ones_like(ks, dtype=float)
    y_bal = np.zeros_like(ks, dtype=float)

    ax1.axhline(2.0, color="#64748B", lw=0.8, ls=":", alpha=0.6)
    ax1.plot(ks, y_2e, "s-", color="#B22222", lw=2.0, ms=5.5,
             label="Diag/Anti $(2,0)$ swap (2 arr.): $|c| / \\binom{2k}{k} = 2$")
    ax1.plot(ks, y_fg, "o-", color="#1B365D", lw=2.0, ms=5.5,
             label="One Col/Row $= 0$ (6 arr.): $\\frac{2k+1}{k+1} = \\binom{2k+1}{k}/\\binom{2k}{k}$")
    ax1.plot(ks, y_e1, "^-", color="#0F766E", lw=2.0, ms=5.5,
             label="Col/Row $\\{2,1\\}$ & Diag/Anti $\\{1,0\\}$ (4 arr.): $\\binom{2k}{k}/\\binom{2k}{k} = 1$")
    ax1.plot(ks, y_bal, "x--", color="#475569", lw=2.0, ms=6.0,
             label="Balanced $(2k+1)^4$: identically $0$ ($H_1, H_{0p}, H_{0u}$)")

    ax1.set_title("(a) Top monomial $|[x^{4k+2}y^{4k+2}]|$ across $2k+(2,1,1,0)$ orbits",
                  fontsize=10.2, fontweight="bold", color="#1B365D", pad=8)
    ax1.set_xlabel("Board parameter $k$ ($n = 4k+3$)", fontsize=9)
    ax1.set_ylabel("Normalized magnitude $|c| / \\binom{2k}{k}$", fontsize=9)
    ax1.set_xticks(ks)
    ax1.set_ylim(-0.22, 2.34)
    ax1.grid(True, color="#E2E8F0", lw=0.65)
    ax1.legend(loc="center right", bbox_to_anchor=(0.99, 0.27), fontsize=7.2,
               framealpha=0.96, edgecolor="#CBD5E1")

    # Right panel: Punctured (2k+2) x (2k+2) grid Lagrange pairing illustration (4x4, k=1)
    ax2.set_xlim(-0.55, 4.35)
    ax2.set_ylim(-0.82, 3.85)
    ax2.axis("off")
    ax2.set_title("(b) Punctured $(2k+2)^2$ grid kills lonely queen $q' = 1$",
                  fontsize=10.2, fontweight="bold", color="#1B365D", pad=8)

    xs = [0.2, 1.0, 2.0, 2.8]
    ys = [0.76, 1.48, 2.24, 2.98]
    p_idx = (2, 1)  # (x0, y0) punctured lonely queen

    # Draw subtle grid lines
    for x in xs:
        ax2.plot([x, x], [ys[0] - 0.14, ys[-1] + 0.14], color="#CBD5E1", lw=0.9, zorder=1)
    for y in ys:
        ax2.plot([xs[0] - 0.14, xs[-1] + 0.14], [y, y], color="#CBD5E1", lw=0.9, zorder=1)

    for ix, x in enumerate(xs):
        for jy, y in enumerate(ys):
            if (ix, jy) == p_idx:
                ax2.scatter([x], [y], s=140, facecolor="#FDECEC", edgecolor="#B22222", lw=2.0, zorder=5)
                ax2.scatter([x], [y], s=32, color="#B22222", zorder=6)
                ax2.annotate("Lonely queen\n$q_0 = (x_0, y_0)$\n$L(x_0,y_0) \\neq 0$",
                             xy=(x + 0.08, y + 0.05), xytext=(3.12, 1.45),
                             fontsize=7.6, fontweight="bold", color="#7F1D1D",
                             arrowprops=dict(arrowstyle="-|>", color="#B22222", lw=1.2),
                             bbox=dict(boxstyle="round,pad=0.25", facecolor="#FDECEC", edgecolor="#B22222", lw=0.9))
            else:
                ax2.scatter([x], [y], s=60, facecolor="#E8F4F2", edgecolor="#0F766E", lw=1.3, zorder=4)
                ax2.text(x, y - 0.17, "0", ha="center", va="top", fontsize=6.8, color="#0F4C46")

    # Equations at bottom & top of panel (b)
    ax2.text(1.5, 3.48, "Every $(x, y) \\neq q_0$ in $U_c \\times U_r$ has $L(x,y) = 0$:",
             ha="center", va="center", fontsize=8.1, color="#1B365D", fontweight="bold")
    box_eq = FancyBboxPatch((-0.40, -0.70), 4.65, 0.70, boxstyle="round,pad=0.1,rounding_size=0.15",
                            facecolor="#F8FAFC", edgecolor="#1B365D", lw=1.0)
    ax2.add_patch(box_eq)
    ax2.text(1.92, -0.35,
             "$\\Phi(U_c, U_r; L) = w_c(x_0)w_r(y_0)L(x_0,y_0) \\neq 0$   vs   $[x^{2k+1}y^{2k+1}](x^2{-}y^2)^{2k+1} = 0$",
             ha="center", va="center", fontsize=7.5, color="#111827")

    fig.tight_layout(w_pad=1.8)
    out = Path(__file__).with_name("coeff_and_puncture.png")
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.1)
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    main()
