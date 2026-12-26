#!/usr/bin/env python3
"""Generate 4-panel regime gallery for the torus modulus locus |a + b z + c w| = 1."""

from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt


def plot_regime(ax, a: float, b: float, c: float, title: str, show_leg: bool = False) -> None:
    ax.set_facecolor('#F8FAFC')
    palette = ['#1B365D', '#0F766E', '#2563EB', '#D97706']
    crimson = '#B91C1C'

    if c == 0.0:
        rhs = (1.0 - a * a - b * b) / (2.0 * a * b)
        if abs(rhs) <= 1.0:
            th = np.arccos(rhs)
            ax.axvline(th, color=palette[0], lw=2.2, label=r'Circle $z = e^{+i\theta_0}$')
            if abs(rhs) < 1.0 - 1e-9:
                ax.axvline(-th, color=palette[2], lw=2.2, label=r'Circle $z = e^{-i\theta_0}$')
    else:
        lo, hi = abs(1.0 - c), 1.0 + c
        cos_hi = (hi * hi - a * a - b * b) / (2.0 * a * b)
        cos_lo = (lo * lo - a * a - b * b) / (2.0 * a * b)
        if cos_hi >= -1.0 and cos_lo <= 1.0:
            u_lo = max(-1.0, min(1.0, cos_lo))
            u_hi = max(-1.0, min(1.0, cos_hi))
            t_min, t_max = np.arccos(u_hi), np.arccos(u_lo)
            eps = 2e-4 if abs(a - b) < 1e-9 else 0.0
            if t_max > t_min + eps:
                idx = 0
                for half in (1.0, -1.0):
                    ts = np.linspace(t_min, t_max - eps, 700)
                    thetas = half * ts
                    hs = a + b * np.exp(1j * thetas)
                    ahs = np.abs(hs)
                    arg_h = np.angle(hs)
                    ratio = np.clip((1.0 - ahs * ahs - c * c) / (2.0 * c * ahs), -1.0, 1.0)
                    delta = np.arccos(ratio)
                    for sign in (1.0, -1.0):
                        phis = (arg_h + sign * delta + np.pi) % (2 * np.pi) - np.pi
                        phis = np.where(np.abs(np.abs(phis) - np.pi) < 1e-4, -np.pi, phis)
                        jumps = np.where(np.abs(np.diff(phis)) > np.pi)[0]
                        th_p = np.insert(thetas, jumps + 1, np.nan)
                        ph_p = np.insert(phis, jumps + 1, np.nan)
                        ax.plot(th_p, ph_p, color=palette[idx], lw=1.8,
                                label=f'$B_{idx + 1}$')
                        idx += 1
        if abs(a - b) < 1e-9 and abs(c - 1.0) < 1e-9:
            ax.axvline(np.pi, color=crimson, lw=2.4, ls='--', clip_on=False, zorder=4, label=r'$C_0$ ($z=-1$)')
            ax.axvline(-np.pi, color=crimson, lw=2.4, ls='--', clip_on=False, zorder=4)

    ticks = [-np.pi, 0, np.pi]
    tlabels = [r'$-\pi$', r'$0$', r'$\pi$']
    ax.set_xlim(-np.pi - 0.12, np.pi + 0.12)
    ax.set_ylim(-np.pi - 0.12, np.pi + 0.12)
    ax.set_xticks(ticks)
    ax.set_xticklabels(tlabels, fontsize=7.8)
    ax.set_yticks(ticks)
    ax.set_yticklabels(tlabels, fontsize=7.8)
    ax.set_title(title, fontsize=8.3, fontweight='bold', color='#1B365D', pad=4)
    ax.grid(True, color='#CBD5E1', lw=0.5, alpha=0.7)
    ax.set_aspect('equal', adjustable='box')
    if show_leg:
        ax.legend(loc='center', fontsize=6.5, frameon=True, facecolor='white',
                  framealpha=0.94, edgecolor='#CBD5E1', handlelength=1.2)


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_png = out_dir / 'torus_locus_regimes.png'
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
        'axes.edgecolor': '#334155',
        'axes.linewidth': 0.85,
    })
    fig, axes = plt.subplots(1, 4, figsize=(10.2, 2.75), dpi=300, facecolor='white')
    fig.subplots_adjust(left=0.055, right=0.99, top=0.84, bottom=0.19, wspace=0.22)

    plot_regime(axes[0], 0.8, 0.7, 0.0, r'A. $(0.8, 0.7, 0)$ (2 circles)')
    plot_regime(axes[1], 1.0, 1.0, 1.0, r'B. $(1, 1, 1)$ (4 + $C_0$ = 5)', show_leg=True)
    plot_regime(axes[2], 0.6, 0.5, 0.7, r'C. $(0.6, 0.5, 0.7)$ (4 branches)')
    plot_regime(axes[3], 0.9, 0.4, 0.2, r'D. $(0.9, 0.4, 0.2)$ (4 short arcs)')

    axes[0].set_ylabel(r'$\arg(w)$', fontsize=8.4, color='#1E293B')
    for ax in axes:
        ax.set_xlabel(r'$\arg(z)$', fontsize=8.2, color='#1E293B', labelpad=2)

    fig.savefig(out_png, dpi=300, facecolor='white')
    plt.close(fig)
    print(f'Wrote {out_png}')


if __name__ == '__main__':
    main()
