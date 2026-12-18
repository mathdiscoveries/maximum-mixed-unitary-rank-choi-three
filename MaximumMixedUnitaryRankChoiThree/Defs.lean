/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Core Definitions for Exact Maximum Mixed-Unitary Rank at Choi Rank Three

Verbatim copies of all 9 specification definitions in `Challenge.lean`.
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

end MaximumMixedUnitaryRankChoiThree
