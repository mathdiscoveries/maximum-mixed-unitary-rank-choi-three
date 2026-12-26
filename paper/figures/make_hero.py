#!/usr/bin/env python3
"""Generate Page-1 wide hero banner for `maximum-mixed-unitary-rank-choi-three`."""

from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch


def compute_torus_branches(a: float, b: float, c: float, n: int = 800):
    """Return list of (theta, phi, label, color) for |a + b e^{it} + c e^{ip}| = 1."""
    lo, hi = abs(1.0 - c), 1.0 + c
    cos_hi = (hi * hi - a * a - b * b) / (2.0 * a * b)
    cos_lo = (lo * lo - a * a - b * b) / (2.0 * a * b)
    u_lo = max(-1.0, min(1.0, cos_lo))
    u_hi = max(-1.0, min(1.0, cos_hi))
    t_min, t_max = np.arccos(u_hi), np.arccos(u_lo)
    palette = ['#1B365D', '#0F766E', '#2563EB', '#D97706']
    labels = [r'$B_1$ (upper, $+$)', r'$B_2$ (upper, $-$)',
              r'$B_3$ (lower, $+$)', r'$B_4$ (lower, $-$)' ]
    branches = []
    idx = 0
    for half in (1.0, -1.0):
        ts = np.linspace(t_min, t_max - 1e-4, n)
        thetas = half * ts
        hs = a + b * np.exp(1j * thetas)
        ahs = np.abs(hs)
        arg_h = np.angle(hs)
        ratio = np.clip((1.0 - ahs * ahs - c * c) / (2.0 * c * ahs), -1.0, 1.0)
        delta = np.arccos(ratio)
        for sign in (1.0, -1.0):
            phis = (arg_h + sign * delta + np.pi) % (2 * np.pi) - np.pi
            # Snap values numerically on the branch cut +/- pi to -pi to prevent jitter
            phis = np.where(np.abs(np.abs(phis) - np.pi) < 1e-4, -np.pi, phis)
            # Insert NaN at wrap-around jumps to avoid spurious vertical lines
            jumps = np.where(np.abs(np.diff(phis)) > np.pi)[0]
            th_p = np.insert(thetas, jumps + 1, np.nan)
            ph_p = np.insert(phis, jumps + 1, np.nan)
            branches.append((th_p, ph_p, labels[idx], palette[idx]))
            idx += 1
    return branches


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_png = out_dir / 'hero_nmax3_banner.png'

    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
        'axes.edgecolor': '#334155',
        'axes.linewidth': 0.9,
    })

    # Aspect ratio 3.7:1 (11.1 x 3.0 in at 300 DPI)
    fig = plt.figure(figsize=(11.1, 3.0), dpi=300, facecolor='white')
    gs = fig.add_gridspec(1, 3, width_ratios=[1.22, 1.25, 1.00], wspace=0.26,
                          left=0.02, right=0.985, top=0.86, bottom=0.17)

    navy = '#1B365D'
    gold = '#C58B2B'
    teal = '#0F766E'
    slate = '#475569'
    crimson = '#B91C1C'
    light_bg = '#F8FAFC'

    # Panel A: Operator-system stratification at r = 3
    ax_a = fig.add_subplot(gs[0, 0])
    ax_a.set_xlim(0, 10)
    ax_a.set_ylim(0, 6)
    ax_a.axis('off')
    ax_a.set_title('A. Choi-Rank-3 Stratification by $s = \\dim_{\\mathbb{C}} S(\\Phi)$',
                   fontsize=9.3, fontweight='bold', color=navy, loc='left', pad=6)

    boxes = [
        (0.15, 4.15, 9.7, 1.45, '#EFF6FF', navy,
         r'$s = 3$: Exact $N(\Phi) = 3$',
         r'Girard et al. Thm. 5 (Lean 4 unconditional, Prop. 8)'),
        (0.15, 2.20, 9.7, 1.45, '#FEF3C7', gold,
         r'$s = 4$ (critical): $N(\Phi) \leq 3$ or $N(\Phi) \leq 5$',
         'Norm. ($I_d\\in L$): noncomm. / comm. $\\mathbb{R}^5$ FB'),
        (0.15, 0.25, 9.7, 1.45, '#F0FDFA', teal,
         r'$s \in \{5,\dots,9\}$: $N(\Phi) \leq 10 - s \leq 5$',
         r'Girard et al. Thm. 3 $\bullet$ $s = 5$ sharp on $M_6(\mathbb{C})$'),
    ]
    for x, y, w, h, fc, ec, t1, t2 in boxes:
        rect = FancyBboxPatch((x, y), w, h, boxstyle='round,pad=0.10,rounding_size=0.20',
                              facecolor=fc, edgecolor=ec, linewidth=1.3)
        ax_a.add_patch(rect)
        ax_a.text(x + 0.28, y + h - 0.44, t1, fontsize=8.1, fontweight='bold',
                  color=navy, va='center', ha='left')
        ax_a.text(x + 0.28, y + 0.42, t2, fontsize=7.0, color='#1E293B',
                  va='center', ha='left')

    # Panel B: Torus modulus locus at a = b = c = 1 (5 path-connected pieces)
    ax_b = fig.add_subplot(gs[0, 1])
    ax_b.set_facecolor(light_bg)
    ax_b.set_title(r'B. Torus Locus $|1 + z + w| = 1$ (5 Pieces)',
                   fontsize=9.3, fontweight='bold', color=navy, loc='left', pad=6)

    for th_p, ph_p, lbl, col in compute_torus_branches(1.0, 1.0, 1.0):
        ax_b.plot(th_p, ph_p, color=col, lw=1.8, label=lbl)

    # Also show w = -1 at both -pi and +pi cleanly for the periodic torus edge
    ax_b.plot([0, np.pi], [np.pi, np.pi], color='#1B365D', lw=1.8, alpha=0.35)
    ax_b.plot([-np.pi, 0], [np.pi, np.pi], color='#D97706', lw=1.8, alpha=0.35)
    # Exceptional circle z = -1 (theta = +/- pi, plotted directly on +/- pi)
    ax_b.axvline(np.pi, color=crimson, lw=2.4, ls='--', clip_on=False, zorder=4, label=r'$C_0$ ($z = -1$)')
    ax_b.axvline(-np.pi, color=crimson, lw=2.4, ls='--', clip_on=False, zorder=4)

    # Limit points (pi, 0), (pi, +/- pi)
    ax_b.scatter([np.pi, -np.pi, np.pi, -np.pi], [0.0, 0.0, np.pi, -np.pi],
                 color=crimson, s=22, zorder=5)

    ax_b.set_xlim(-np.pi - 0.12, np.pi + 0.12)
    ax_b.set_ylim(-np.pi - 0.12, np.pi + 0.12)
    ticks = [-np.pi, -np.pi / 2, 0, np.pi / 2, np.pi]
    tlabels = [r'$-\pi$', r'$-\pi/2$', r'$0$', r'$\pi/2$', r'$\pi$']
    ax_b.set_xticks(ticks)
    ax_b.set_xticklabels(tlabels, fontsize=7.6)
    ax_b.set_yticks(ticks)
    ax_b.set_yticklabels(tlabels, fontsize=7.6)
    ax_b.set_xlabel(r'$\arg(z)$', fontsize=8.0, color='#1E293B', labelpad=2)
    ax_b.set_ylabel(r'$\arg(w)$', fontsize=8.0, color='#1E293B', labelpad=2)
    ax_b.grid(True, color='#CBD5E1', lw=0.5, alpha=0.7)
    ax_b.legend(loc='center', fontsize=6.6, frameon=True, facecolor='white',
                framealpha=0.94, edgecolor='#CBD5E1', ncol=1, handlelength=1.4,
                borderpad=0.38, labelspacing=0.25)

    # Panel C: Rank-only bounds & exact closure at r = 3
    ax_c = fig.add_subplot(gs[0, 2])
    ax_c.set_facecolor(light_bg)
    ax_c.set_title(r'C. Exact Closure $N_{\max}(3) = 5$',
                   fontsize=9.3, fontweight='bold', color=navy, loc='left', pad=6)

    rs = np.array([1, 2, 3, 4, 5])
    rs2 = np.array([2, 3, 4, 5])
    ub_g = rs**2 - rs + 1
    ub_h = rs2**2 - rs2
    lb_g = 2 * rs2 - 2

    ax_c.plot(rs, ub_g, 'o--', color='#64748B', lw=1.2, ms=4, label=r'Girard $r^2-r+1$')
    ax_c.plot(rs2, ub_h, 's-', color=navy, lw=1.5, ms=4.5, label=r'He $r^2-r$ ($r\geq 2$)')
    ax_c.plot(rs2, lb_g, '^:', color=teal, lw=1.3, ms=4.5, label=r'Girard $2r-2$ ($r\geq 2$)')

    # Shaded open region for r = 4, 5 and eliminated [5, 6] bar at r = 3
    ax_c.plot([3, 3], [5, 6], color=crimson, lw=3.0, alpha=0.45, label=r'Ruled out ($N=6$)')
    ax_c.scatter([3], [6], marker='x', color=crimson, s=48, lw=1.8, zorder=6)
    ax_c.scatter([3], [5], marker='*', color=gold, edgecolor=navy, s=165, lw=0.8,
                 zorder=7, label=r'$N_{\max}(3)=5$ (exact)')
    ax_c.annotate('5', xy=(3.06, 4.78), xytext=(3.58, 2.2), fontsize=8.2, fontweight='bold',
                  color=navy, ha='center', va='center',
                  arrowprops=dict(arrowstyle='->', color=gold, lw=1.15))

    ax_c.set_xticks(rs)
    ax_c.set_xticklabels([str(x) for x in rs], fontsize=7.8)
    ax_c.set_yticks([0, 5, 10, 15, 20])
    ax_c.tick_params(axis='y', labelsize=7.6)
    ax_c.set_xlim(0.7, 5.35)
    ax_c.set_ylim(0, 22.5)
    ax_c.set_xlabel(r'Choi rank $r$', fontsize=8.0, color='#1E293B', labelpad=2)
    ax_c.set_ylabel(r'Mixed-unitary rank $N$', fontsize=8.0, color='#1E293B', labelpad=2)
    ax_c.grid(True, color='#CBD5E1', lw=0.5, alpha=0.7)
    ax_c.legend(loc='upper left', fontsize=5.8, frameon=True, facecolor='white',
                framealpha=0.92, edgecolor='#CBD5E1', handlelength=1.4,
                borderpad=0.3, labelspacing=0.2)

    fig.savefig(out_png, dpi=300, facecolor='white')
    plt.close(fig)
    print(f'Wrote {out_png}')


if __name__ == '__main__':
    main()
