#!/usr/bin/env python3
"""Generate proof and Lean 4 architecture DAG figure for `maximum-mixed-unitary-rank-choi-three`."""

from __future__ import annotations

from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_png = out_dir / 'proof_architecture.png'
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
    })

    fig, ax = plt.subplots(figsize=(10.2, 3.05), dpi=300, facecolor='white')
    fig.subplots_adjust(left=0.01, right=0.99, top=0.95, bottom=0.03)
    ax.set_xlim(0, 16)
    ax.set_ylim(-0.05, 5.45)
    ax.axis('off')

    navy = '#1B365D'
    teal = '#0F766E'
    gold = '#C58B2B'
    slate = '#475569'

    def box(x, y, w, h, fc, ec, title, sub, tag=''):
        r = FancyBboxPatch((x, y), w, h, boxstyle='round,pad=0.08,rounding_size=0.16',
                           facecolor=fc, edgecolor=ec, linewidth=1.2, zorder=3)
        ax.add_patch(r)
        ax.text(x + w / 2, y + h - 0.42, title, fontsize=7.5, fontweight='bold',
                color=navy, ha='center', va='center', zorder=4)
        ax.text(x + w / 2, y + 0.25, sub, fontsize=6.5, color='#1E293B',
                ha='center', va='center', zorder=4)
        if tag:
            ax.text(x + w - 0.10, y + h - 0.08, tag, fontsize=5.3, fontweight='bold',
                    color=ec, ha='right', va='top', zorder=5)

    def arrow(x1, y1, x2, y2, rad=0.0):
        ax.annotate('', xy=(x2, y2), xytext=(x1, y1),
                    arrowprops=dict(arrowstyle='-|>', color=slate, lw=1.15,
                                    shrinkA=2, shrinkB=2,
                                    connectionstyle=f'arc3,rad={rad}'),
                    zorder=1)

    # Column headers
    for cx, label in [(1.9, 'Foundations & Tools'), (6.25, 'Critical s = 4 & Bounds'),
                      (10.65, 'Global Bounds & Witness'), (14.25, 'Main Theorem')]:
        ax.text(cx, 5.20, label, fontsize=8.0, fontweight='bold', color=navy, ha='center', va='center')

    # Col 1 (x = 0.25, w = 3.3)
    box(0.25, 3.55, 3.3, 0.98, '#EFF6FF', navy, 'C01: Prop. 7 (ChannelBasics)', r'$r \leq s \leq r^2$, $M \leq r^2 - s + 1$', 'SUPP')
    box(0.25, 2.35, 3.3, 0.98, '#F0FDFA', teal, 'C04: Prop. 5 (TorusLocus)', r'$|a+bz+cw|=1$ ($\leq 5$ pieces)', 'CORE')
    box(0.25, 1.15, 3.3, 0.98, '#EFF6FF', navy, 'C03: Prop. 6 (FenchelBunt)', r'$\leq n$ pieces in $\mathbb{R}^n \Rightarrow \leq n$ pts', 'SUPP')
    box(0.25, 0.05, 3.3, 0.92, '#F1F5F9', slate, 'SpectralTools + Noncomm', r'Simul. diag. & involutions ($N \leq 3$)')

    # Col 2 (x = 4.6, w = 3.3)
    box(4.60, 3.45, 3.3, 1.05, '#EFF6FF', navy, 'C02: Prop. 8 (OpSysDimThree)', r'$r = 3, s = 3 \Rightarrow N(\Phi) = 3$', 'SUPP')
    box(4.60, 1.65, 3.3, 1.20, '#F0FDFA', teal, 'C05: Thm. 3 (OpSysDimFour)', r'$r = 3, s = 4 \Rightarrow N(\Phi) \leq 5$', 'CORE')

    # Col 3 (x = 8.95, w = 3.4)
    box(8.95, 2.85, 3.4, 1.15, '#F0FDFA', teal, 'C06: Thm. 2 (Main)', r'$\forall d, r=3 \Rightarrow 3 \leq N(\Phi) \leq 5$', 'CORE')
    box(8.95, 0.95, 3.4, 1.15, '#F0FDFA', teal, 'C07: Prop. 4 (LowerBound)', r'$d = 6$ witness: $r = 3, N = 5$', 'CORE')

    # Col 4 (x = 13.0, w = 2.75)
    box(13.00, 1.85, 2.75, 1.45, '#FEF3C7', gold, 'C08: Thm. 1\n(Main)', r'$N_{\max}(3) = 5$' + '\n8/8 unconditional', 'MAIN')

    # Arrows (routed cleanly without crossing box interiors; C02 uses ChannelBasics infrastructure, not C01)
    arrow(1.90, 4.55, 10.65, 4.05, rad=-0.11)     # C01 -> C06 (s >= 5, arcs cleanly above C02)
    ax.text(6.25, 4.74, r'$s \geq 5 \Rightarrow M \leq 10 - s \leq 5$',
            fontsize=6.4, color=slate, ha='center', va='center',
            bbox=dict(boxstyle='round,pad=0.14', facecolor='white', edgecolor='none', alpha=0.88))
    arrow(3.57, 2.84, 4.58, 2.45)                 # C04 -> C05
    arrow(3.57, 1.64, 4.58, 2.08)                 # C03 -> C05
    arrow(3.57, 0.55, 4.58, 1.80)                 # Spectral/Noncomm -> C05
    arrow(3.57, 0.72, 4.58, 3.62, rad=0.06)       # Spectral -> C02
    arrow(7.92, 3.95, 8.93, 3.55)                 # C02 -> C06
    arrow(7.92, 2.25, 8.93, 3.18)                 # C05 -> C06
    arrow(12.37, 3.35, 12.98, 2.80)               # C06 -> C08
    arrow(12.37, 1.52, 12.98, 2.30)               # C07 -> C08

    fig.savefig(out_png, dpi=300, facecolor='white')
    plt.close(fig)
    print(f'Wrote {out_png}')


if __name__ == '__main__':
    main()
