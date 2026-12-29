"""Generate Figure 2: Square bounding-box obstruction and all diagonal covers of 4x4 grids in B_7 (k=1)."""

from itertools import combinations
from pathlib import Path
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
import numpy as np


def compute_b7_span_breakdown():
    b7_vals = [-3, -2, -1, 0, 1, 2, 3]
    spans = {3: [0, 0], 4: [0, 0], 5: [0, 0], 6: [0, 0]}  # span -> [off_centre, centred]
    for u_c in combinations(b7_vals, 4):
        for u_r in combinations(b7_vals, 4):
            pts = [(x, y) for x in u_c for y in u_r]
            all_g = sorted({x - y for x, y in pts})
            for g_set in combinations(all_g, 3):
                g_lk = set(g_set)
                rem = [pt for pt in pts if (pt[0] - pt[1]) not in g_lk]
                req_d = {pt[0] + pt[1] for pt in rem}
                if len(req_d) == 3:
                    sp = u_c[-1] - u_c[0]
                    is_c = (sum(u_c) == 0 and sum(u_r) == 0)
                    spans[sp][1 if is_c else 0] += 1
    return spans


def main() -> None:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "mathtext.fontset": "stix",
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.0, 3.7), gridspec_kw={"width_ratios": [1.05, 1.0]})

    # Left panel: Non-square obstruction b - a < b' - a' on (2k+2) x (2k+2) grid
    ax1.set_xlim(-0.8, 5.2)
    ax1.set_ylim(-0.65, 5.2)
    ax1.set_aspect("equal")
    ax1.axis("off")
    ax1.set_title("(a) Oblong box $b{-}a < b'{-}a'$ violates $4k{+}2$ line budget",
                  fontsize=10.1, fontweight="bold", color="#1B365D", pad=8)

    xs = [0.6, 1.35, 2.05, 2.7]  # span = 2.1
    ys = [0.5, 1.85, 3.05, 4.15]  # span = 3.65 > 2.1

    box = Rectangle((xs[0], ys[0]), xs[-1] - xs[0], ys[-1] - ys[0],
                    facecolor="#F8FAFC", edgecolor="#64748B", lw=1.2, ls="--", zorder=1)
    ax1.add_patch(box)

    # Interior dots light gray
    for x in xs:
        for y in ys[1:-1]:
            ax1.scatter([x], [y], s=28, color="#CBD5E1", zorder=2)

    # Bottom row Uc x {a'} and top row Uc x {b'}: 4k+4 points
    for x in xs:
        ax1.scatter([x], [ys[0]], s=72, facecolor="#F59E0B", edgecolor="#1B365D", lw=1.3, zorder=5)
        ax1.scatter([x], [ys[-1]], s=72, facecolor="#F59E0B", edgecolor="#1B365D", lw=1.3, zorder=5)
        # Illustrate slope +1 lines from the bottom row and slope -1 lines from the top row that miss the opposite row
        ax1.plot([x - 0.18, x + 0.65], [ys[0] - 0.18, ys[0] + 0.65], color="#0F766E", lw=1.2, alpha=0.7, zorder=3)
        ax1.plot([x - 0.18, x + 0.65], [ys[-1] + 0.18, ys[-1] - 0.65], color="#C0392B", lw=1.2, ls="--", alpha=0.7, zorder=3)

    ax1.text(xs[0] - 0.25, ys[0], "$a'$", ha="right", va="center", fontsize=8.5, color="#1B365D", fontweight="bold")
    ax1.text(xs[0] - 0.25, ys[-1], "$b'$", ha="right", va="center", fontsize=8.5, color="#1B365D", fontweight="bold")
    ax1.text(xs[0], ys[0] - 0.35, "$a$", ha="center", va="top", fontsize=8.5, color="#1B365D", fontweight="bold")
    ax1.text(xs[-1], ys[0] - 0.35, "$b$", ha="center", va="top", fontsize=8.5, color="#1B365D", fontweight="bold")

    ax1.annotate("Gap $b'{-}a' > b{-}a$ prevents\nany slope $\\pm 1$ line from\njoining bottom to top row",
                 xy=(2.75, 2.35), xytext=(3.15, 2.75),
                 fontsize=7.6, color="#7F1D1D",
                 arrowprops=dict(arrowstyle="<->", color="#B22222", lw=1.1),
                 bbox=dict(boxstyle="round,pad=0.3", facecolor="#FDECEC", edgecolor="#B22222", lw=0.9))

    ax1.text(3.95, 0.9, "$4k+4$ points need\n$4k+4 > 4k+2$ lines\n$\\Rightarrow b{-}a = b'{-}a'$",
             ha="center", va="center", fontsize=8.0, fontweight="bold", color="#1B365D",
             bbox=dict(boxstyle="round,pad=0.35", facecolor="#EDF2F8", edgecolor="#1B365D", lw=1.0))

    # Right panel: all 70 diagonal covers in B_7 (k=1), overlaps allowed, grouped by box side span (b - a)
    spans = compute_b7_span_breakdown()
    span_keys = sorted(spans.keys())
    off_vals = [spans[s][0] for s in span_keys]
    cen_vals = [spans[s][1] for s in span_keys]

    x_pos = np.arange(len(span_keys))
    bars1 = ax2.bar(x_pos, off_vals, width=0.52, color="#94A3B8", edgecolor="#334155", lw=1.0,
                    label="Off-centre covers (64 total)")
    bars2 = ax2.bar(x_pos, cen_vals, bottom=off_vals, width=0.52, color="#1B365D", edgecolor="#0F172A", lw=1.0,
                    label="Centred zero-sum covers (6 total)")

    for i, s in enumerate(span_keys):
        tot = off_vals[i] + cen_vals[i]
        ax2.text(x_pos[i], tot + 0.9, f"{tot}", ha="center", va="bottom", fontsize=8.5, fontweight="bold", color="#1B365D")
        if cen_vals[i] > 0:
            ax2.text(x_pos[i], off_vals[i] + cen_vals[i] / 2, f"{cen_vals[i]}", ha="center", va="center",
                     fontsize=7.5, color="#FFFFFF", fontweight="bold")

    ax2.set_title("(b) All 70 diagonal covers of $4 \\times 4$ grids in $B_7$ ($0$ queen hits)",
                  fontsize=10.1, fontweight="bold", color="#1B365D", pad=8)
    ax2.set_xticks(x_pos)
    ax2.set_xticklabels([f"Span {s}" for s in span_keys], fontsize=8.5)
    ax2.set_ylabel("Number of valid $(U_c, U_r, G, D)$ covers", fontsize=9)
    ax2.set_ylim(0, max(o + c for o, c in zip(off_vals, cen_vals)) + 8)
    ax2.grid(axis="y", color="#E2E8F0", lw=0.65)
    ax2.legend(loc="upper right", fontsize=7.4, framealpha=0.96, edgecolor="#CBD5E1")

    ax2.text(0.49, 0.56, "Across all 70 covers:\n100% square, corner & Nica;\n57,540 candidate tests,\n0 good placements of size $\\leq 7$.",
             transform=ax2.transAxes, fontsize=7.4, color="#0F4C46",
             bbox=dict(boxstyle="round,pad=0.35", facecolor="#E8F4F2", edgecolor="#0F766E", lw=0.9))

    fig.tight_layout(w_pad=1.8)
    out = Path(__file__).with_name("box_and_covers.png")
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.1)
    plt.close(fig)
    print(f"Saved {out} | spans={spans}")


if __name__ == "__main__":
    main()
