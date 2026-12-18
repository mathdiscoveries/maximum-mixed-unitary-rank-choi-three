/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Connected.PathConnected

/-!
# Palomar Challenge: Exact Maximum Mixed-Unitary Rank at Choi Rank Three (`N_max(3) = 5`)

Definitions verbatim as in `MaximumMixedUnitaryRankChoiThree/Defs.lean`; eight compared
theorems matched by `Solution.lean` via `comparator.json`.

All eight theorems are proved unconditionally in `Solution.lean` and the library modules
outside `Challenge.lean`, with zero external hypotheses and standard axioms `{propext, Classical.choice, Quot.sound}`.
-/

@[expose] public section

namespace MaximumMixedUnitaryRankChoiThree

open scoped BigOperators Matrix

/-- A complex `d × d` matrix `U` is unitary if `U * Uᴴ = 1` and `Uᴴ * U = 1`. -/
def IsUnitary {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1

/-- The Choi matrix `J(Φ) = ∑_{j,l} Φ(E_{j,l}) ⊗ E_{j,l}` of a map
`Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ`, indexed by
`Fin d × Fin d` with `J(Φ)_{(i,j), (k,l)} = Φ(E_{j,l})_{i,k}`. -/
def choiMatrix {d : ℕ} (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => Φ (Matrix.single p.2 q.2 1) p.1 q.1

/-- The Choi rank of `Φ` is the matrix rank of its Choi matrix `J(Φ)`. -/
noncomputable def choiRank {d : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) : ℕ :=
  (choiMatrix Φ).rank

/-- A map `Φ : M_d(ℂ) → M_d(ℂ)` admits a mixed-unitary decomposition of length `N`
if there exist strictly positive weights summing to `1` and `N` unitary `d × d`
matrices whose conjugations average to `Φ` on every input matrix `X`. -/
def HasMixedUnitaryDecomp {d : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) (N : ℕ) : Prop :=
  ∃ (w : Fin N → ℝ) (U : Fin N → Matrix (Fin d) (Fin d) ℂ),
    (∀ a, 0 < w a) ∧
    (∑ a : Fin N, w a = 1) ∧
    (∀ a, IsUnitary (U a)) ∧
    (∀ X : Matrix (Fin d) (Fin d) ℂ,
      Φ X = ∑ a : Fin N, (w a : ℂ) • (U a * X * (U a)ᴴ))

/-- `Φ` is a mixed-unitary channel if it admits a mixed-unitary decomposition of
some finite length `N`. -/
def IsMixedUnitaryChannel {d : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ N : ℕ, HasMixedUnitaryDecomp Φ N

/-- `N` is the exact mixed-unitary rank of `Φ`: `Φ` admits a mixed-unitary
decomposition of length `N` and none of strictly smaller length. -/
def IsMixedUnitaryRank {d : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) (N : ℕ) : Prop :=
  HasMixedUnitaryDecomp Φ N ∧ ∀ M, HasMixedUnitaryDecomp Φ M → N ≤ M

/-- The Kraus subspace `L(Φ) ⊆ M_d(ℂ)` corresponding to the column space of `J(Φ)`:
the complex span of matrices whose vectorizations lie in the image of `choiMatrix Φ`. -/
noncomputable def krausSubspace {d : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) :
    Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) :=
  Submodule.span ℂ
    { A : Matrix (Fin d) (Fin d) ℂ |
      ∃ v : Fin d × Fin d → ℂ, (fun p => A p.1 p.2) = (choiMatrix Φ).mulVec v }

/-- The operator system `S(Φ) = span_ℂ { Xᴴ * Y : X, Y ∈ L(Φ) }` of `Φ`. -/
noncomputable def operatorSystem {d : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) :
    Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) :=
  Submodule.span ℂ
    { Z : Matrix (Fin d) (Fin d) ℂ |
      ∃ X ∈ krausSubspace Φ, ∃ Y ∈ krausSubspace Φ, Z = Xᴴ * Y }

/-- The operator-system dimension `s(Φ) = dim_ℂ S(Φ)`. -/
noncomputable def operatorSystemDim {d : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) : ℕ :=
  Module.finrank ℂ (operatorSystem Φ)

/-- Theorem 1 (Girard et al., arXiv:2003.14405, Theorem 3 — proved unconditionally):
Every mixed-unitary channel `Φ` on `M_d(ℂ)` with Choi rank `r` and operator-system
dimension `s` satisfies `r ≤ s ≤ r^2` and admits a mixed-unitary decomposition of
length at most `r^2 - s + 1`. -/
theorem mixed_unitary_rank_le_sq_sub_opSys_add_one
    {d : ℕ} (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hmu : IsMixedUnitaryChannel Φ) :
    choiRank Φ ≤ operatorSystemDim Φ ∧
    operatorSystemDim Φ ≤ (choiRank Φ) ^ 2 ∧
    ∃ M : ℕ, M ≤ (choiRank Φ) ^ 2 - operatorSystemDim Φ + 1 ∧
      HasMixedUnitaryDecomp Φ M := by
  sorry

/-- Theorem 2 (Girard et al., arXiv:2003.14405, Theorem 5 at `r = 3` — proved unconditionally):
Every mixed-unitary channel `Φ` on `M_d(ℂ)` with Choi rank `3` and operator-system
dimension `3` has exact mixed-unitary rank `3`. -/
theorem choi_rank_three_opSys_dim_three
    {d : ℕ} (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hmu : IsMixedUnitaryChannel Φ)
    (hr : choiRank Φ = 3)
    (hs : operatorSystemDim Φ = 3) :
    IsMixedUnitaryRank Φ 3 := by
  sorry

/-- Theorem 3 (Fenchel–Bunt theorem for `≤ n` path-connected pieces in `ℝ^n`):
If `A ⊆ (Fin n → ℝ)` (`n ≥ 1`) is covered by at most `n` path-connected subsets of `A`,
then every finite positive convex combination of points of `A` equals a positive convex
combination of at most `n` points of `A`. -/
theorem fenchel_bunt_path_connected
    (n : ℕ) (hn : 1 ≤ n)
    (A : Set (Fin n → ℝ))
    (m : ℕ) (hm : m ≤ n) (S : Fin m → Set (Fin n → ℝ))
    (hS_sub : ∀ j, S j ⊆ A)
    (hS_conn : ∀ j, IsPathConnected (S j))
    (hA_cov : A ⊆ ⋃ j, S j)
    (M : ℕ) (w : Fin M → ℝ) (y : Fin M → Fin n → ℝ)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hy : ∀ i, y i ∈ A) :
    ∃ (K : ℕ) (w' : Fin K → ℝ) (y' : Fin K → Fin n → ℝ),
      K ≤ n ∧
      (∀ i, 0 < w' i) ∧
      (∑ i, w' i = 1) ∧
      (∀ i, y' i ∈ A) ∧
      ∑ i, w' i • y' i = ∑ i, w i • y i := by
  sorry

/-- Theorem 4 (Torus modulus locus cover):
For all real parameters `a > 0`, `b > 0`, `c ≥ 0`, the locus
`{(z, w) ∈ 𝕋² : |a + b z + c w| = 1}` is covered by at most `5` path-connected subsets. -/
theorem torus_modulus_locus_covered_by_five
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    ∃ (m : ℕ) (S : Fin m → Set (ℂ × ℂ)),
      m ≤ 5 ∧
      (∀ j, S j ⊆ { p : ℂ × ℂ | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖(a : ℂ) + (b : ℂ) * p.1 + (c : ℂ) * p.2‖ = 1 }) ∧
      (∀ j, IsPathConnected (S j)) ∧
      { p : ℂ × ℂ | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖(a : ℂ) + (b : ℂ) * p.1 + (c : ℂ) * p.2‖ = 1 } ⊆ ⋃ j, S j := by
  sorry

/-- Theorem 5 (Critical operator-system dimension `s = 4`):
Every mixed-unitary channel `Φ` on `M_d(ℂ)` with Choi rank `3` and operator-system
dimension `4` admits a mixed-unitary decomposition of length at most `5`. -/
theorem choi_rank_three_opSys_dim_four_le_five
    {d : ℕ} (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hmu : IsMixedUnitaryChannel Φ)
    (hr : choiRank Φ = 3)
    (hs : operatorSystemDim Φ = 4) :
    ∃ M : ℕ, M ≤ 5 ∧ HasMixedUnitaryDecomp Φ M := by
  sorry

/-- Theorem 6 (Universal Choi-rank-3 upper bound):
Every mixed-unitary channel `Φ` on `M_d(ℂ)` (`d : ℕ`) of Choi rank `3` has exact
mixed-unitary rank `N` satisfying `3 ≤ N ≤ 5`. -/
theorem choi_rank_three_mixed_unitary_rank_le_five
    {d : ℕ} (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hmu : IsMixedUnitaryChannel Φ)
    (hr : choiRank Φ = 3) :
    ∃ N : ℕ, IsMixedUnitaryRank Φ N ∧ 3 ≤ N ∧ N ≤ 5 := by
  sorry

/-- Theorem 7 (Sharp lower-bound witness at `d = 6`):
There exists a mixed-unitary channel `Φ` on `M_6(ℂ)` of Choi rank `3` whose exact
mixed-unitary rank is `5`. -/
theorem choi_rank_three_witness_rank_five :
    ∃ Φ : Matrix (Fin 6) (Fin 6) ℂ → Matrix (Fin 6) (Fin 6) ℂ,
      IsMixedUnitaryChannel Φ ∧ choiRank Φ = 3 ∧ IsMixedUnitaryRank Φ 5 := by
  sorry

/-- Theorem 8 (Exact maximum mixed-unitary rank at Choi rank three, `N_max(3) = 5`):
Across all finite dimensions `d : ℕ`, every mixed-unitary channel on `M_d(ℂ)` of Choi
rank `3` has exact mixed-unitary rank `N` with `3 ≤ N ≤ 5`, and `5` is attained in some
finite dimension `d` (with explicit `M_6(ℂ)` attainment proved separately in
`choi_rank_three_witness_rank_five`). -/
theorem exact_maximum_mixed_unitary_rank_choi_three :
    (∀ (d : ℕ) (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ),
      IsMixedUnitaryChannel Φ → choiRank Φ = 3 →
        ∃ N : ℕ, IsMixedUnitaryRank Φ N ∧ 3 ≤ N ∧ N ≤ 5) ∧
    (∃ (d : ℕ) (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ),
      IsMixedUnitaryChannel Φ ∧ choiRank Φ = 3 ∧ IsMixedUnitaryRank Φ 5) := by
  sorry

end MaximumMixedUnitaryRankChoiThree
