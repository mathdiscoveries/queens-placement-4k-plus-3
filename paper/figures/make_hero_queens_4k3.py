"""Generate the 3-panel hero banner for queens-placement-4k-plus-3 (300 DPI)."""

from pathlib import Path
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
import numpy as np


def draw_panel_a(ax) -> None:
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 10)
    ax.axis("off")
    ax.set_title("(a) Exact all-$k$ case reduction on $B_{4k+3}$", fontsize=10.5, fontweight="bold", color="#1B365D", pad=8)

    def box(x, y, w, h, text, fc, ec, tc="#111111", fw="normal", fs=8.3):
        p = FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.18,rounding_size=0.25",
                           facecolor=fc, edgecolor=ec, linewidth=1.3)
        ax.add_patch(p)
        ax.text(x + w / 2, y + h / 2, text, ha="center", va="center",
                fontsize=fs, fontweight=fw, color=tc, linespacing=1.22)

    # Root
    box(1.1, 7.9, 7.8, 1.45,
        "Good placement $Q$ on $[-(2k{+}1),\\,2k{+}1]^2$\nwith $|Q| \\le 4k+3$ and $q'$ lonely queens",
        "#EDF2F8", "#1B365D", tc="#1B365D", fw="bold", fs=8.6)

    # Arrows from root
    ax.annotate("", xy=(2.1, 6.9), xytext=(3.6, 7.85),
                arrowprops=dict(arrowstyle="-|>", color="#555555", lw=1.2))
    ax.annotate("", xy=(5.0, 6.9), xytext=(5.0, 7.85),
                arrowprops=dict(arrowstyle="-|>", color="#555555", lw=1.2))
    ax.annotate("", xy=(7.9, 6.9), xytext=(6.4, 7.85),
                arrowprops=dict(arrowstyle="-|>", color="#1B365D", lw=1.4))

    # Left: unbalanced
    box(0.2, 4.35, 3.3, 2.35,
        "Unbalanced slopes\n$\\min_d a_d \\le 2k$\n\\emph{Alon $(2,1,1,0)$ step}\n$\\mathbf{Eliminated\\;(\\forall k \\ge 0)}$",
        "#FDECEC", "#B22222", tc="#7F1D1D", fs=8.0)

    # Middle: H1 lonely queen
    box(3.8, 4.35, 2.55, 2.35,
        "Balanced $H_1$\n$a_d = 2k{+}1,\\; q' = 1$\n\\emph{Punctured $(2k{+}2)^2$}\n$\\mathbf{Eliminated\\;(\\forall k \\ge 0)}$",
        "#FDECEC", "#B22222", tc="#7F1D1D", fs=8.0)

    # Right: Residual q'=0
    box(6.65, 4.35, 3.15, 2.35,
        "Sole residual $q' = 0$\nAll $4$ slopes balanced:\n$a_d = 2k+1$",
        "#E8F4F2", "#0F766E", tc="#0F4C46", fw="bold", fs=8.1)

    ax.annotate("", xy=(6.4, 2.75), xytext=(7.6, 4.3),
                arrowprops=dict(arrowstyle="-|>", color="#0F766E", lw=1.2))
    ax.annotate("", xy=(8.65, 2.75), xytext=(8.4, 4.3),
                arrowprops=dict(arrowstyle="-|>", color="#0F766E", lw=1.2))

    # Subboxes H_0p, H_0u
    box(4.75, 0.45, 2.65, 2.15,
        "$H_{0p}: |Q| = 4k+2$\nCentred $[-b, b]^2$\n$0 \\in G \\cap D$ (open)",
        "#F3F7FA", "#1B365D", tc="#1B365D", fs=7.9)
    box(7.65, 0.45, 2.25, 2.15,
        "$H_{0u}: |Q| = 4k+3$\nSquare box, Nica,\n$|U \\cap Q| \\le 1$ (open)",
        "#F3F7FA", "#1B365D", tc="#1B365D", fs=7.9)

    ax.text(2.3, 1.35, "Note: $H_{0p}, H_{0u}$ proved\nempty for $k=0,1$;\n$H_{0u}$ open for $k \\ge 2$.",
            ha="center", va="center", fontsize=7.6, color="#475569",
            bbox=dict(boxstyle="round,pad=0.3", facecolor="#F8FAFC", edgecolor="#CBD5E1", lw=0.8))


def draw_panel_b(ax) -> None:
    ax.set_xlim(-3.7, 3.7)
    ax.set_ylim(-3.7, 3.7)
    ax.set_aspect("equal")
    ax.set_title("(b) Centred $4 \\times 4$ cover ($G{=}D{=}\\{-5,0,5\\}$)",
                 fontsize=9.6, fontweight="bold", color="#1B365D", pad=8)

    coords = list(range(-3, 4))
    uc = [-3, -2, 2, 3]
    ur = [-3, -2, 2, 3]
    dc = [-1, 0, 1]

    # Shade defined rows and cols faintly
    for c in dc:
        ax.axvspan(c - 0.42, c + 0.42, color="#E2E8F0", alpha=0.55, zorder=0)
        ax.axhspan(c - 0.42, c + 0.42, color="#E2E8F0", alpha=0.55, zorder=0)

    # Box boundary dashed rectangle [-3, 3]^2
    rect = plt.Rectangle((-3, -3), 6, 6, fill=False, edgecolor="#475569", lw=1.1, ls=":", zorder=1)
    ax.add_patch(rect)

    # Diagonal lines x - y = g for g in (-5, 0, 5)
    t = np.linspace(-3.4, 3.4, 200)
    for idx, g in enumerate([-5, 0, 5]):
        lbl = "Diag $x{-}y\\in G$" if idx == 0 else None
        ax.plot(t, t - g, color="#0F766E", lw=1.7, alpha=0.88, zorder=2, label=lbl)
    # Antidiagonal lines x + y = e for e in (-5, 0, 5)
    for idx, e in enumerate([-5, 0, 5]):
        lbl = "Anti $x{+}y\\in D$" if idx == 0 else None
        ax.plot(t, e - t, color="#C0392B", lw=1.6, ls="--", alpha=0.88, zorder=2, label=lbl)

    # All board lattice dots lightly
    for x in coords:
        for y in coords:
            ax.scatter([x], [y], s=14, color="#94A3B8", zorder=1)

    # Grid points of U = Uc x Ur separated into boundary (12) vs interior (4)
    bx, by, ix, iy = [], [], [], []
    for x in uc:
        for y in ur:
            if x in (-3, 3) or y in (-3, 3):
                bx.append(x)
                by.append(y)
            else:
                ix.append(x)
                iy.append(y)
    ax.scatter(ix, iy, s=58, facecolor="#FFFFFF", edgecolor="#1B365D", lw=1.5, zorder=4, label="Interior $U$")
    ax.scatter(bx, by, s=72, facecolor="#F59E0B", edgecolor="#1B365D", lw=1.4, zorder=5, label="Boundary $U$ (12)")

    ax.set_xticks(coords)
    ax.set_yticks(coords)
    ax.tick_params(labelsize=8, length=2)
    ax.set_xlabel("Column $x$", fontsize=8.5, labelpad=2)
    ax.set_ylabel("Row $y$", fontsize=8.5, labelpad=2)
    ax.legend(loc="center", fontsize=6.9, framealpha=0.94, edgecolor="#CBD5E1",
              ncol=2, handlelength=1.4, columnspacing=0.8)


def draw_panel_c(ax) -> None:
    # Exact verified values of m_3(n) from Table 1 of Oh, Schmitt, Wang (2025) / OEIS A219760
    m3 = {
        1: 1, 2: 4, 3: 4, 4: 4, 5: 6, 6: 6, 7: 8, 8: 9, 9: 10,
        10: 10, 11: 12, 12: 12, 13: 14, 14: 15, 15: 16, 16: 17, 17: 18, 18: 18,
        19: 20, 20: 21, 21: 22, 22: 23, 23: 24, 24: 25, 25: 26, 26: 26, 27: 28,
    }
    ns = np.array(sorted(m3.keys()))
    diff = np.array([m3[n] - n for n in ns])

    ax.set_title("(c) Exact excess $m_3(n) - n$ vs proven bounds ($n \\leq 27$)",
                 fontsize=10.5, fontweight="bold", color="#1B365D", pad=8)

    # Reference bounds
    ax.axhline(1, color="#0F766E", lw=1.0, ls="--", alpha=0.65, label="Gardner odd conjecture ($n{+}1$)")
    ax.axhline(0, color="#64748B", lw=0.9, ls=":", alpha=0.8)
    ax.axhline(-1, color="#B22222", lw=1.1, ls="-.", alpha=0.75, label="CPSW lower bound on $4k{+}3$ ($n{-}1$)")

    mask_4k3 = (ns % 4 == 3)
    mask_4k1 = (ns % 4 == 1) & (ns >= 5)
    mask_other = ~(mask_4k3 | mask_4k1)

    ax.scatter(ns[mask_other], diff[mask_other], s=32, color="#64748B", marker="o", zorder=3,
               label="Exact $m_3(n)$, $n$ even or $1$")
    ax.scatter(ns[mask_4k1], diff[mask_4k1], s=42, color="#1B365D", marker="s", zorder=4,
               label="Exact $4k{+}1$ ($m_3 \\geq n{+}1$, OSW 2025)")
    ax.scatter(ns[mask_4k3], diff[mask_4k3], s=58, color="#C0392B", marker="D", edgecolor="#7F1D1D",
               lw=0.8, zorder=5, label="Exact $4k{+}3$ ($m_3 = n{+}1$, open for general $k$)")

    ax.annotate("$n{=}3$\nexh.", xy=(3, 1.09), xytext=(4.3, 1.85),
                fontsize=7.2, ha="center", color="#7F1D1D",
                arrowprops=dict(arrowstyle="-|>", color="#7F1D1D", lw=0.9))
    ax.annotate("$n{=}7$\nSAT", xy=(7, 1.09), xytext=(7.2, 1.85),
                fontsize=7.2, ha="center", color="#7F1D1D",
                arrowprops=dict(arrowstyle="-|>", color="#7F1D1D", lw=0.9))
    ax.annotate("$n{=}11$\nSAT", xy=(11, 0.90), xytext=(11.0, 0.35),
                fontsize=7.2, ha="center", color="#7F1D1D",
                arrowprops=dict(arrowstyle="-|>", color="#7F1D1D", lw=0.9))

    ax.set_title("(c) Exact excess $m_3(n) - n$ ($n \\leq 27$)", fontsize=9.8, fontweight="bold", color="#1B365D", pad=8)

    ax.set_xlim(0.2, 27.8)
    ax.set_ylim(-1.35, 2.75)
    ax.set_xticks([3, 7, 11, 15, 19, 23, 27])
    ax.set_yticks([-1, 0, 1, 2])
    ax.set_yticklabels(["$n-1$", "$n$", "$n+1$", "$n+2$"], fontsize=8)
    ax.tick_params(axis="x", labelsize=8)
    ax.set_xlabel("Board size $n \\equiv 3\\;(\\mathrm{mod}\\;4)$ marked", fontsize=8.5, labelpad=2)
    ax.grid(axis="y", color="#E2E8F0", lw=0.6)
    ax.legend(loc="upper right", bbox_to_anchor=(0.99, 0.99), fontsize=6.4, framealpha=0.96, edgecolor="#CBD5E1",
              ncol=1, borderpad=0.35, labelspacing=0.22)


def main() -> None:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "mathtext.fontset": "stix",
    })

    fig, axes = plt.subplots(1, 3, figsize=(11.4, 3.15), gridspec_kw={"width_ratios": [1.22, 0.90, 1.12]})
    ax = axes[0]
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 10)
    ax.axis("off")
    ax.set_title("(a) All-$k$ case reduction on $B_{4k+3}$", fontsize=10.2, fontweight="bold", color="#1B365D", pad=8)

    def box(x, y, w, h, text, fc, ec, tc="#111111", fw="normal", fs=7.2):
        p = FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.14,rounding_size=0.2",
                           facecolor=fc, edgecolor=ec, linewidth=1.2)
        ax.add_patch(p)
        ax.text(x + w / 2, y + h / 2, text, ha="center", va="center",
                fontsize=fs, fontweight=fw, color=tc, linespacing=1.24)

    box(0.65, 7.95, 8.7, 1.4,
        "Good placement $Q$ on $[-(2k+1),\\; 2k+1]^2$\n$|Q| \\leq 4k+3$, with $q'$ lonely queens",
        "#EDF2F8", "#1B365D", tc="#1B365D", fw="bold", fs=8.0)
    ax.annotate("", xy=(1.65, 6.85), xytext=(3.3, 7.85), arrowprops=dict(arrowstyle="-|>", color="#555555", lw=1.2))
    ax.annotate("", xy=(4.95, 6.85), xytext=(4.95, 7.85), arrowprops=dict(arrowstyle="-|>", color="#555555", lw=1.2))
    ax.annotate("", xy=(8.35, 6.85), xytext=(6.6, 7.85), arrowprops=dict(arrowstyle="-|>", color="#0F766E", lw=1.4))

    box(0.10, 4.35, 3.05, 2.35,
        "Unbalanced slopes\n$\\min_d a_d \\leq 2k$\nAlon $2k+(2,1,1,0)$\nEliminated ($\\forall k \\geq 0$)",
        "#FDECEC", "#B22222", tc="#7F1D1D", fs=7.1)
    box(3.48, 4.35, 2.90, 2.35,
        "Balanced $H_1$\n$a_d = 2k+1,\\; q' = 1$\nPunctured $(2k+2)^2$\nEliminated ($\\forall k \\geq 0$)",
        "#FDECEC", "#B22222", tc="#7F1D1D", fs=7.1)
    box(6.72, 4.35, 3.18, 2.35,
        "Sole residual $q' = 0$\nAll 4 slopes balanced\n$a_d = 2k+1$",
        "#E8F4F2", "#0F766E", tc="#0F4C46", fw="bold", fs=7.4)

    ax.annotate("", xy=(5.80, 2.65), xytext=(7.6, 4.25), arrowprops=dict(arrowstyle="-|>", color="#0F766E", lw=1.2))
    ax.annotate("", xy=(8.65, 2.65), xytext=(8.5, 4.25), arrowprops=dict(arrowstyle="-|>", color="#0F766E", lw=1.2))

    box(4.45, 0.35, 2.55, 2.15,
        "$H_{0p}: |Q| = 4k+2$\nCentred $[-b, b]^2$\n$0 \\in G \\cap D$ ($n \\geq 31$)",
        "#F3F7FA", "#1B365D", tc="#1B365D", fs=7.1)
    box(7.32, 0.35, 2.58, 2.15,
        "$H_{0u}: |Q| = 4k+3$\nSquare $U$, Nica sums\n$|U \\cap Q| \\leq 1$ ($n \\geq 31$)",
        "#F3F7FA", "#1B365D", tc="#1B365D", fs=7.1)
    ax.text(2.10, 1.35, "Exact $m_3 = n+1$ ($n \\leq 27$)\nsettles both cases ($k \\leq 6$);\nopen for general $k$ ($n \\geq 31$).",
            ha="center", va="center", fontsize=6.9, color="#475569",
            bbox=dict(boxstyle="round,pad=0.32", facecolor="#F8FAFC", edgecolor="#CBD5E1", lw=0.8))

    draw_panel_b(axes[1])
    draw_panel_c(axes[2])

    fig.tight_layout(w_pad=1.6)
    out = Path(__file__).with_name("hero_queens_4k3.png")
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.1)
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    main()
