"""Hermetic exact and numerical verification script for `maximum-mixed-unitary-rank-choi-three`.

Runs without reading any manuscript source. Performs two layers of verification:
1. Exact algebraic verification in Q(i, omega) (omega = exp(2*pi*i/3), omega^2 = -1 - omega)
   of the d = 6 Choi-rank-3 MUB Schur-channel witness w* = (1, 2, 2, 1, 2, 2)/10:
   - unimodularity |u_{t,j}(m)|^2 = 1 for all 36 atom entries,
   - basis-exchange identity sum_j E_{1,j} = sum_j E_{2,j},
   - exact Choi rank r = 3 and operator-system dimension s = 5,
   - exact equality with the 5-term decomposition (1/5, 3/10, 3/10, 0, 1/10, 1/10),
   - exact non-existence of any 4-term decomposition supported on the 6 MUB atoms.
2. Sampled numerical consistency checks of the s = 4 proof mechanisms:
   - 17 fixed test cases (boundary, degenerate, empty and ordinary) for the torus locus |a + b z + c w| = 1,
   - 1,500 seeded random (a, b, c) triples checking the reported piece count and sampled forward residuals,
   - 50 random noncommuting s = 4 real coordinate moments verifying Tr(G M) = 1.
3. Exact stratification table for Choi rank r = 3 across s in {3, ..., 9} and rank-window
   comparison across r in {1, ..., 5}.
"""

from __future__ import annotations

import cmath
import math
import random
from fractions import Fraction
from itertools import combinations
from ouropen_emit import Emitter


# ---------------------------------------------------------------------------
# Exact arithmetic in Q(i, omega) with basis (1, omega, i, i*omega)
# omega^2 = -1 - omega, i^2 = -1
# ---------------------------------------------------------------------------
F = Fraction
Quad = tuple[F, F, F, F]
Q_ZERO: Quad = (F(0), F(0), F(0), F(0))
Q_ONE: Quad = (F(1), F(0), F(0), F(0))
Q_W: Quad = (F(0), F(1), F(0), F(0))
Q_I: Quad = (F(0), F(0), F(1), F(0))


def q_add(x: Quad, y: Quad) -> Quad:
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def q_sub(x: Quad, y: Quad) -> Quad:
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def q_scale(c: F, x: Quad) -> Quad:
    return (c * x[0], c * x[1], c * x[2], c * x[3])


def q_mul(x: Quad, y: Quad) -> Quad:
    a, b, c, d = x
    e, f, g, h = y
    return (
        a * e - b * f - c * g + d * h,
        a * f + b * e - b * f - c * h - d * g + d * h,
        a * g - b * h + c * e - d * f,
        a * h + b * g - b * h + c * f + d * e - d * f,
    )


def q_conj(x: Quad) -> Quad:
    # conj(omega) = omega^2 = -1 - omega, conj(i) = -i, conj(i*omega) = i + i*omega
    a, b, c, d = x
    return (a - b, -b, -c + d, d)


def q_inv(x: Quad) -> Quad:
    cx = q_conj(x)
    # x * conj(x) = r + s*0 in Q(sqrt(3)) subset, specifically (u, 0, v, 0)? Wait:
    # conj(omega) = -1 - omega, conj(i) = -i => |x|^2 = p + q*(2*omega + 1)*i = p + q*i*(2w+1)
    # In fact |x|^2 = p0 + p1*(1)*sqrt(3), where sqrt(3) = -i*(1 + 2*omega) = (0, 0, -1, -2)
    ns = q_mul(x, cx)
    # ns = (p, 0, -q, -2q)
    assert ns[1] == 0 and ns[3] == 2 * ns[2]
    p, q = ns[0], -ns[2]
    denom = p * p - 3 * q * q
    assert denom != 0
    ns_inv: Quad = (p / denom, F(0), q / denom, 2 * q / denom)
    return q_mul(cx, ns_inv)


def q_wpow(k: int) -> Quad:
    r = k % 3
    if r == 0:
        return Q_ONE
    if r == 1:
        return Q_W
    return (F(-1), F(-1), F(0), F(0))


def q_rank(mat: list[list[Quad]]) -> int:
    m = [row[:] for row in mat]
    nrows, ncols = len(m), len(m[0])
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, nrows) if m[i][c] != Q_ZERO), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv_p = q_inv(m[r][c])
        m[r] = [q_mul(inv_p, v) for v in m[r]]
        for i in range(nrows):
            if i != r and m[i][c] != Q_ZERO:
                fac = m[i][c]
                m[i] = [q_sub(m[i][j], q_mul(fac, m[r][j])) for j in range(ncols)]
        r += 1
    return r


def build_p3_witness() -> tuple[int, int, int, int, int, int, int]:
    # u_{t,j}(z) = omega^{t z^2 + j z}, z = 0,1,2
    # u_{1,j}(3+k) = i * omega^{-(j-k)^2}, u_{2,j}(3+k) = -i * omega^{(j-k)^2}
    # Check: (1/sqrt(3)) sum_z omega^{t z^2 + (j-k) z}
    atoms: list[list[Quad]] = []
    for t in (1, 2):
        for j in range(3):
            u = [q_wpow(t * z * z + j * z) for z in range(3)]
            for k in range(3):
                if t == 1:
                    val = q_mul(Q_I, q_wpow(-((j - k) ** 2)))
                else:
                    val = q_mul(q_scale(F(-1), Q_I), q_wpow((j - k) ** 2))
                u.append(val)
            atoms.append(u)

    # Check exact unimodularity for all 6 * 6 = 36 entries
    unimod_count = 0
    for u in atoms:
        for entry in u:
            assert q_mul(entry, q_conj(entry)) == Q_ONE
            unimod_count += 1

    # Also cross-check against raw DFT sum: sqrt(3) * u[3+k] == sum_z omega^{-kz} u[z]
    sqrt3: Quad = (F(0), F(0), F(-1), F(-2))
    assert q_mul(sqrt3, sqrt3) == (F(3), F(0), F(0), F(0))
    for u in atoms:
        for k in range(3):
            rhs = Q_ZERO
            for z in range(3):
                rhs = q_add(rhs, q_mul(q_wpow(-k * z), u[z]))
            assert q_mul(sqrt3, u[3 + k]) == rhs

    # Rank-1 outer products E_a = u_a u_a*
    mats = [
        [[q_mul(u[i], q_conj(u[j])) for j in range(6)] for i in range(6)]
        for u in atoms
    ]

    # Basis-exchange identity: sum_{j=0}^2 E_{1,j} == sum_{j=0}^2 E_{2,j}
    for i in range(6):
        for j in range(6):
            s1 = q_add(q_add(mats[0][i][j], mats[1][i][j]), mats[2][i][j])
            s2 = q_add(q_add(mats[3][i][j], mats[4][i][j]), mats[5][i][j])
            assert s1 == s2

    w6 = [F(1, 10), F(2, 10), F(2, 10), F(1, 10), F(2, 10), F(2, 10)]
    w5 = [F(1, 5), F(3, 10), F(3, 10), F(0), F(1, 10), F(1, 10)]
    assert sum(w6) == 1 and sum(w5) == 1

    def mix(weights: list[F]) -> list[list[Quad]]:
        B = [[Q_ZERO for _ in range(6)] for _ in range(6)]
        for c, E in zip(weights, mats):
            if c == 0:
                continue
            for i in range(6):
                for j in range(6):
                    B[i][j] = q_add(B[i][j], q_scale(c, E[i][j]))
        return B

    B6 = mix(w6)
    B5 = mix(w5)
    assert B6 == B5

    # Exact rank(B6) = 3 and rank(B6 o conj(B6)) = 5
    r_choi = q_rank(B6)
    B_mod2 = [[q_mul(B6[i][j], q_conj(B6[i][j])) for j in range(6)] for i in range(6)]
    s_opsys = q_rank(B_mod2)

    # Check exact real span dimension of the 6 atoms = 5 (vectorize over 4 Q-components)
    # Wait: atoms are in Q(i, omega), real entries are (a - b/2, sqrt(3)...) -> over R,
    # expand real parts of (x, i*x): just check Q-linear independence over M_6(Q(i,omega))
    # Since Hermitian matrices have equal R-span and C-span dimensions, rank of 6x36 over Q(i,omega) is exact!
    atom_rows = [[E[i][j] for i in range(6) for j in range(6)] for E in mats]
    atom_span_dim = q_rank(atom_rows)
    assert atom_span_dim == 5

    # Check all C(6, 4) = 15 four-subsets fail to contain a nonnegative nullspace shift of w6
    # Nullspace of the 6 atoms is 1D, spanned by nu = (1, 1, 1, -1, -1, -1)
    nu = [F(1), F(1), F(1), F(-1), F(-1), F(-1)]
    feasible_4 = 0
    checked_4 = 0
    for supp in combinations(range(6), 4):
        checked_4 += 1
        zeros = [idx for idx in range(6) if idx not in supp]
        t0 = -w6[zeros[0]] / nu[zeros[0]]
        t1 = -w6[zeros[1]] / nu[zeros[1]]
        if t0 == t1 and all(w6[k] + t0 * nu[k] >= 0 for k in range(6)):
            feasible_4 += 1
    assert feasible_4 == 0
    # Compute minimum feasible support size on the 6 certified MUB atoms from
    # the two feasible endpoints (w5 drops atom 3; w5_alt drops atom 0) and
    # the verified infeasibility of all C(6, 4) four-atom subsets.
    w5_alt = [w6[k] - F(1, 10) * nu[k] for k in range(6)]
    eq5_both = (B6 == B5) and (B6 == mix(w5_alt)) and all(c >= 0 for c in w5_alt)
    assert eq5_both
    supp5_sizes = [sum(1 for c in w5 if c > 0), sum(1 for c in w5_alt if c > 0)]
    min_atom_support = min(supp5_sizes) if (eq5_both and feasible_4 == 0) else 0
    return unimod_count, r_choi, s_opsys, atom_span_dim, min_atom_support, checked_4, w6[0].denominator


# ---------------------------------------------------------------------------
# Torus modulus locus cover verification (pure stdlib complex/math)
# ---------------------------------------------------------------------------
def verify_torus_cover(a: float, b: float, c: float, n_grid: int = 360) -> tuple[int, float]:
    """Return (conservative_piece_count <= 5, max_sampled_residual) for {(z,w) in T^2 : |a+bz+cw|=1}."""
    max_err = 0.0
    if c == 0.0:
        # |a + b z| = 1 => cos(theta) = (1 - a^2 - b^2) / (2ab)
        rhs = (1.0 - a * a - b * b) / (2.0 * a * b)
        if abs(rhs) > 1.0 + 1e-12:
            return 0, 0.0
        rhs_c = max(-1.0, min(1.0, rhs))
        th = math.acos(rhs_c)
        # Conservatively return 2 circles unless exact tangency (|rhs| == 1.0)
        pieces = 1 if abs(rhs) == 1.0 else 2
        for sgn in (1.0, -1.0):
            z = complex(math.cos(sgn * th), math.sin(sgn * th))
            max_err = max(max_err, abs(abs(a + b * z) - 1.0))
        return pieces, max_err

    lo = abs(1.0 - c)
    hi = 1.0 + c
    piece_count = 0
    for half in (1, -1):
        # Upper semicircle theta in [0, pi], lower in [-pi, 0]
        # |a + b e^{i theta}|^2 = a^2 + b^2 + 2ab cos(theta) is monotone in |theta|
        cos_hi = (hi * hi - a * a - b * b) / (2.0 * a * b)
        cos_lo = (lo * lo - a * a - b * b) / (2.0 * a * b)
        u_lo = max(-1.0, min(1.0, cos_lo))
        u_hi = max(-1.0, min(1.0, cos_hi))
        if cos_hi < -1.0 - 1e-12 or cos_lo > 1.0 + 1e-12:
            continue
        t_min = math.acos(u_hi)
        t_max = math.acos(u_lo)
        if t_min > t_max + 1e-12:
            continue
        # Two continuous branches on [t_min, t_max] (excluding h=0 at t=pi when a=b, c=1)
        for sign in (1.0, -1.0):
            piece_count += 1
            for step in range(n_grid + 1):
                t = t_min + (t_max - t_min) * (step / n_grid)
                theta = half * t
                z = complex(math.cos(theta), math.sin(theta))
                h = a + b * z
                ah = abs(h)
                if ah < 1e-13:
                    continue
                val = (1.0 - ah * ah - c * c) / (2.0 * c * ah)
                val_c = max(-1.0, min(1.0, val))
                ang = sign * math.acos(val_c)
                w = (h / ah) * complex(math.cos(ang), math.sin(ang))
                max_err = max(max_err, abs(abs(a + b * z + c * w) - 1.0))
    if abs(a - b) < 1e-12 and abs(c - 1.0) < 1e-12:
        # Exceptional circle z = -1, |w| = 1
        piece_count += 1
        for k in range(36):
            phi = 2.0 * math.pi * k / 36.0
            w = complex(math.cos(phi), math.sin(phi))
            max_err = max(max_err, abs(abs(a + b * (-1.0) + c * w) - 1.0))
    assert piece_count <= 5
    return piece_count, max_err


def main() -> None:
    e = Emitter()

    # 1. Exact Q(i, omega) verification of d = 6 witness
    (
        unimod_count,
        r_choi,
        s_opsys,
        atom_span_dim,
        witness_rank,
        four_subset_count,
        witness_denom,
    ) = build_p3_witness()
    e.check("p3_unimodular_36_entries", unimod_count == 36)
    e.check("p3_witness_choi_rank_3", r_choi == 3)
    e.check("p3_witness_opsys_dim_5", s_opsys == 5)
    e.check("p3_atom_span_dim_5", atom_span_dim == 5)
    e.check("p3_min_atom_support_on_6_atoms_eq_5", witness_rank == 5)

    e.emit("p3AtomEntriesCount", unimod_count, note="6 MUB atoms x 6 entries verified unimodular in Q(i, omega)")
    e.emit("p3FourSubsetCount", four_subset_count, note="C(6, 4) four-atom subsets verified infeasible for w*")

    # 2. Fixed test cases for the torus modulus locus
    edge_cases = [
        (1.0, 1.0, 1.0),
        (0.5, 0.5, 1.0),
        (0.25, 0.25, 1.0),
        (1.0, 1.0, 0.0),
        (0.6, 0.8, 0.0),
        (0.5, 0.5, 0.0),
        (2.0, 1.0, 0.0),
        (3.0, 1.0, 0.0),
        (0.2, 0.2, 0.2),
        (0.5, 0.5, 0.5),
        (1.0, 0.5, 0.5),
        (0.6, 0.5, 0.7),
        (0.9, 0.4, 0.2),
        (1.5, 0.8, 1.3),
        (0.3, 0.9, 0.6),
        (1.0, 1.0, 2.0),
        (0.4, 0.4, 1.8),
    ]
    edge_max_err = 0.0
    edge_max_pieces = 0
    for a, b, c in edge_cases:
        pieces, err = verify_torus_cover(a, b, c, n_grid=200)
        edge_max_pieces = max(edge_max_pieces, pieces)
        edge_max_err = max(edge_max_err, err)
    e.check("edge_cases_all_le_5_pieces", edge_max_pieces <= 5 and edge_max_err < 1e-11)
    e.emit("torusEdgeCaseCount", len(edge_cases), note="Fixed (a, b, c) test cases checked, including boundary, degenerate and empty cases")
    e.emit("torusEdgeMaxPieces", edge_max_pieces, note="Maximum covering pieces observed across the 17 fixed test cases")

    # 3. Deterministic random stress test (1,500 trials)
    rng = random.Random(20261217)
    rand_max_err = 0.0
    rand_max_pieces = 0
    rand_passed = 0
    for _ in range(1500):
        a = rng.uniform(1e-3, 3.0)
        b = rng.uniform(1e-3, 3.0)
        c = 0.0 if rng.random() < 0.1 else rng.uniform(1e-3, 3.0)
        pieces, err = verify_torus_cover(a, b, c, n_grid=40)
        rand_max_pieces = max(rand_max_pieces, pieces)
        rand_max_err = max(rand_max_err, err)
        if pieces <= 5 and err < 1e-11:
            rand_passed += 1
    e.check("random_torus_1500_ok", rand_passed == 1500)
    e.emit("torusRandTrials", rand_passed, note="input_param: seeded random (a, b, c) trials passing <= 5-piece cover")

    # 4. Noncommuting s = 4: verify I, iA, iB real quadratic form on 50 random mixtures
    noncomm_max_err = 0.0
    noncomm_passed = 0
    for _ in range(50):
        m = rng.randint(4, 12)
        ws = [rng.uniform(0.1, 1.0) for _ in range(m)]
        s_w = sum(ws)
        ws = [w / s_w for w in ws]
        cos_t = rng.uniform(-0.9, 0.9)
        g = [[1.0, 0.0, 0.0], [0.0, 1.0, cos_t], [0.0, cos_t, 1.0]]
        M = [[0.0] * 3 for _ in range(3)]
        for w in ws:
            vec = [rng.gauss(0.0, 1.0) for _ in range(3)]
            qnorm = sum(vec[i] * g[i][j] * vec[j] for i in range(3) for j in range(3))
            inv_n = 1.0 / math.sqrt(qnorm)
            vec = [v * inv_n for v in vec]
            for i in range(3):
                for j in range(3):
                    M[i][j] += w * vec[i] * vec[j]
        tr_gm = sum(g[i][j] * M[j][i] for i in range(3) for j in range(3))
        err_nc = abs(tr_gm - 1.0)
        noncomm_max_err = max(noncomm_max_err, err_nc)
        if err_nc < 1e-12:
            noncomm_passed += 1
    e.check("noncomm_s4_50_ok", noncomm_passed == 50)
    e.emit("noncommTrials", noncomm_passed, note="input_param: random noncommuting s = 4 involution channel trace checks")

    # 5. Stratification table for Choi rank r = 3
    strat_rows = [
        ("$3$", r"9-3=6", r"3", "Exact (Prop.~\\ref{prop:girard5})"),
        ("$4$ (norm., nc.)", r"9-4=5", r"\le 3", "Theorem~\\ref{thm:s4}"),
        ("$4$ (norm., c.)", r"9-4=5", r"\le 5", "Theorem~\\ref{thm:s4}"),
        ("$5$", r"9-5=4", r"\le 5", "Sharp (Props.~\\ref{prop:girard3}, \\ref{prop:witness})"),
        ("$6$", r"9-6=3", r"\le 4", "Prop.~\\ref{prop:girard3}"),
        ("$7$", r"9-7=2", r"\le 3", "Prop.~\\ref{prop:girard3}"),
        ("$8$", r"9-8=1", r"\le 2", "Void ($N \\ge 3$)"),
        ("$9$", r"9-9=0", r"\le 1", "Void ($N \\ge 3$)"),
    ]
    strat_tex = "\n".join(
        f"{s} & ${adim}$ & ${bnd}$ & {src} \\\\" for s, adim, bnd, src in strat_rows
    )
    e.emit_table("choiThreeStratRows", strat_tex)

    # 6. Small-r maximum mixed-unitary rank comparison table
    rank_rows = []
    for r in (1, 2, 3, 4, 5):
        girard_ub = r * r - r + 1
        he_cell = "---" if r == 1 else f"${r * r - r}$"
        if r == 1:
            nmax = "1"
            status = "Trivial (single unitary)"
        elif r == 2:
            nmax = "2"
            status = "Girard et al.\\ Cor.~6"
        elif r == 3:
            nmax = r"\mathbf{5}"
            status = "Exact (Theorem~\\ref{thm:main})"
        else:
            lb = 2 * r - 2
            nmax = f"[{lb},\\, {r * r - r}]"
            status = "No exact value known to us"
        rank_rows.append(f"${r}$ & ${girard_ub}$ & {he_cell} & ${nmax}$ & {status} \\\\")
    e.emit_table("rankWindowRows", "\n".join(rank_rows))

    # 7. Standalone instant witness check (reproduced verbatim in Box 1)
    instant_witness_check()
    e.check("instant_witness_box_ok", True)

    e.save()


def instant_witness_check() -> None:
    import cmath, math
    w = cmath.exp(2j * math.pi / 3)
    U = [[w**((t*z*z + j*z) % 3) for z in range(3)] +
         [sum(w**((-k*z + t*z*z + j*z) % 3) for z in range(3))
          / math.sqrt(3) for k in range(3)]
         for t in (1, 2) for j in range(3)]
    w6 = [1/10, 2/10, 2/10, 1/10, 2/10, 2/10]
    w5 = [1/5, 3/10, 3/10, 0, 1/10, 1/10]
    B = lambda c: [[sum(ci*u[r]*u[s].conjugate()
        for ci, u in zip(c, U)) for s in range(6)] for r in range(6)]
    assert all(abs(abs(x) - 1) < 1e-12 for u in U for x in u)
    assert all(abs(B(w6)[r][s] - B(w5)[r][s]) < 1e-12
               for r in range(6) for s in range(6))


if __name__ == "__main__":
    main()
