/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import MaximumMixedUnitaryRankChoiThree.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Channel Basics, Choi Rank, Operator Systems, and Theorem 1 (`N ≤ r² - s + 1`)

Establishes the foundational linear-algebraic machinery for finite-dimensional
mixed-unitary quantum channels:
1. Unitary matrix helpers and vectorization `vecOfMatrix`.
2. Exact Choi matrix formula `choiMatrix_eq_sum_vecMulVec`, showing
   `krausSubspace Φ = span_ℂ (range U)` and `choiRank Φ = finrank_ℂ (krausSubspace Φ)`.
3. Channel invariances under left unitary multiplication and unitary conjugation,
   producing normalized decompositions containing `1 ∈ krausSubspace`.
4. Hermitian subspace dimension `finrank_ℝ (hermSubmodule r) = r²` and the
   star-preserving operator-system map `opSysMap`.
5. General Carathéodory support reduction and **Theorem 1**
   (`mixed_unitary_rank_le_sq_sub_opSys_add_one`: Girard et al. Theorem 3, `N ≤ r² - s + 1`).
-/

@[expose] public section

namespace MaximumMixedUnitaryRankChoiThree

open scoped BigOperators Matrix
open Finset

/-! ### Section 1: Elementary complex & unitary helpers -/

lemma mul_star_self_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, mul_star_self_eq_normSq]

lemma real_smul_matrix_eq_complex_smul {m n : ℕ} (r : ℝ) (M : Matrix (Fin m) (Fin n) ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j
  simp [Complex.real_smul]

lemma isUnitary_one {d : ℕ} : IsUnitary (1 : Matrix (Fin d) (Fin d) ℂ) := by
  simp [IsUnitary]

lemma isUnitary_of_conjTranspose_mul_eq_one {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (h : Uᴴ * U = 1) : IsUnitary U :=
  ⟨mul_eq_one_comm.mp h, h⟩

lemma isUnitary_of_mul_conjTranspose_eq_one {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (h : U * Uᴴ = 1) : IsUnitary U :=
  ⟨h, mul_eq_one_comm.mp h⟩

lemma IsUnitary.conjTranspose {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} (hU : IsUnitary U) :
    IsUnitary Uᴴ := by
  refine ⟨?_, ?_⟩
  · simpa [Matrix.conjTranspose_conjTranspose] using hU.2
  · simpa [Matrix.conjTranspose_conjTranspose] using hU.1

lemma IsUnitary.mul {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℂ}
    (hU : IsUnitary U) (hV : IsUnitary V) : IsUnitary (U * V) := by
  refine ⟨?_, ?_⟩
  · calc (U * V) * (U * V)ᴴ = U * (V * Vᴴ) * Uᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by rw [hV.1]
      _ = 1 := by simp [hU.1]
  · calc (U * V)ᴴ * (U * V) = Vᴴ * (Uᴴ * U) * V := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Vᴴ * 1 * V := by rw [hU.2]
      _ = 1 := by simp [hV.2]

lemma IsUnitary.smul_phase {d : ℕ} {α : ℂ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hα : ‖α‖ = 1) (hU : IsUnitary U) : IsUnitary (α • U) := by
  have hαmul : α * star α = 1 := by
    rw [mul_star_self_eq_normSq, Complex.normSq_eq_norm_sq, hα]; norm_num
  have hαmul' : star α * α = 1 := by rw [mul_comm, hαmul]
  refine ⟨?_, ?_⟩
  · calc (α • U) * (α • U)ᴴ = (α * star α) • (U * Uᴴ) := by
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
      _ = 1 := by rw [hαmul, hU.1, one_smul]
  · calc (α • U)ᴴ * (α • U) = (star α * α) • (Uᴴ * U) := by
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [hαmul', hU.2, one_smul]

lemma IsUnitary.left_mul_injective {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} (hU : IsUnitary U) :
    Function.Injective (fun X : Matrix (Fin d) (Fin d) ℂ => U * X) := by
  intro X Y hXY
  have := congrArg (fun M => Uᴴ * M) hXY
  simpa only [← Matrix.mul_assoc, hU.2, Matrix.one_mul] using this

lemma IsUnitary.conj_injective {d : ℕ} {W : Matrix (Fin d) (Fin d) ℂ} (hW : IsUnitary W) :
    Function.Injective (fun X : Matrix (Fin d) (Fin d) ℂ => Wᴴ * X * W) := by
  intro X Y hXY
  have h1 := congrArg (fun M => W * M * Wᴴ) hXY
  have hlhs : ∀ A : Matrix (Fin d) (Fin d) ℂ, W * (Wᴴ * A * W) * Wᴴ = A := fun A => by
    calc W * (Wᴴ * A * W) * Wᴴ = (W * Wᴴ) * A * (W * Wᴴ) := by simp [Matrix.mul_assoc]
      _ = A := by rw [hW.1, Matrix.one_mul, Matrix.mul_one]
  simpa only [hlhs] using h1

/-! ### Section 2: Vectorization and Choi matrix of a mixed-unitary channel -/

/-- Linear equivalence vectorizing `Matrix (Fin d) (Fin d) ℂ` to `Fin d × Fin d → ℂ`. -/
def vecOfMatrix {d : ℕ} : Matrix (Fin d) (Fin d) ℂ ≃ₗ[ℂ] (Fin d × Fin d → ℂ) where
  toFun A p := A p.1 p.2
  invFun v := Matrix.of fun i j => v (i, j)
  left_inv A := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma choiMatrix_unitary_conj {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    choiMatrix (fun X => U * X * Uᴴ) =
      Matrix.vecMulVec (vecOfMatrix U) (star (vecOfMatrix U)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [choiMatrix, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hinner : ∀ x : Fin d,
      ∑ y : Fin d, U i y * Matrix.single j l (1 : ℂ) y x =
        if x = l then U i j else 0 := by
    intro x
    rw [Finset.sum_eq_single j]
    · by_cases hxl : x = l
      · subst hxl; simp
      · simp [Matrix.single, Ne.symm hxl, hxl]
    · intro y _ hyj
      simp [Matrix.single, Ne.symm hyj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hinner]
  rw [Finset.sum_eq_single l]
  · simp only [↓reduceIte]
    rfl
  · intro x _ hxl; simp [hxl]
  · intro hl; exact absurd (Finset.mem_univ l) hl

lemma choiMatrix_eq_sum_vecMulVec {d N : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    {w : Fin N → ℝ} {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hΦ : ∀ X, Φ X = ∑ a : Fin N, (w a : ℂ) • (U a * X * (U a)ᴴ)) :
    choiMatrix Φ =
      ∑ a : Fin N, (w a : ℂ) • Matrix.vecMulVec (vecOfMatrix (U a)) (star (vecOfMatrix (U a))) := by
  ext p q
  simp only [choiMatrix, Matrix.of_apply, hΦ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := congrArg (fun M => M p q) (choiMatrix_unitary_conj (U a))
  simp only [choiMatrix, Matrix.of_apply] at h1
  rw [h1]

/-- For a mixed-unitary decomposition with strictly positive weights, `krausSubspace Φ`
equals the complex span of the Kraus unitaries `U a`. -/
lemma krausSubspace_eq_span_range {d N : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    {w : Fin N → ℝ} {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hw_pos : ∀ a, 0 < w a)
    (hΦ : ∀ X, Φ X = ∑ a : Fin N, (w a : ℂ) • (U a * X * (U a)ᴴ)) :
    krausSubspace Φ = Submodule.span ℂ (Set.range U) := by
  have hJ := choiMatrix_eq_sum_vecMulVec hΦ
  let W₁ : Submodule ℂ (Fin d × Fin d → ℂ) := LinearMap.range (choiMatrix Φ).mulVecLin
  let W₂ : Submodule ℂ (Fin d × Fin d → ℂ) :=
    Submodule.span ℂ (Set.range fun a => vecOfMatrix (U a))
  have hW₁_le_W₂ : W₁ ≤ W₂ := by
    rintro _ ⟨v, rfl⟩
    have hmul : (choiMatrix Φ).mulVecLin v =
        ∑ a : Fin N,
          ((w a : ℂ) * (∑ q : Fin d × Fin d, star (vecOfMatrix (U a) q) * v q)) •
            vecOfMatrix (U a) := by
      ext p
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hJ, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply,
        Finset.sum_apply, Pi.smul_apply]
      calc ∑ q : Fin d × Fin d,
              (∑ a : Fin N, (w a : ℂ) * (vecOfMatrix (U a) p * star (vecOfMatrix (U a) q))) * v q
          = ∑ q : Fin d × Fin d, ∑ a : Fin N,
              (w a : ℂ) * (vecOfMatrix (U a) p * star (vecOfMatrix (U a) q)) * v q := by
            refine Finset.sum_congr rfl fun q _ => Finset.sum_mul ..
        _ = ∑ a : Fin N, ∑ q : Fin d × Fin d,
              (w a : ℂ) * (vecOfMatrix (U a) p * star (vecOfMatrix (U a) q)) * v q :=
            Finset.sum_comm
        _ = ∑ a : Fin N,
              (w a : ℂ) * (∑ q : Fin d × Fin d, star (vecOfMatrix (U a) q) * v q) *
                vecOfMatrix (U a) p := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => by ring
    rw [hmul]
    refine Submodule.sum_mem W₂ fun a _ => ?_
    exact Submodule.smul_mem W₂ _ (Submodule.subset_span ⟨a, rfl⟩)
  -- Compare finranks via the row matrix M_{a, p} = star (vecOfMatrix (U a) p)
  let M : Matrix (Fin N) (Fin d × Fin d) ℂ := Matrix.of fun a p => star (vecOfMatrix (U a) p)
  have hker_le : LinearMap.ker (choiMatrix Φ).mulVecLin ≤ LinearMap.ker M.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hquad : (dotProduct (star v) ((choiMatrix Φ).mulVec v)).re = 0 := by
      rw [Matrix.mulVecLin_apply] at hv
      rw [hv, dotProduct_zero, Complex.zero_re]
    have hquad_eq :
        (dotProduct (star v) ((choiMatrix Φ).mulVec v)).re =
          ∑ a : Fin N, w a * Complex.normSq (∑ q : Fin d × Fin d, star (vecOfMatrix (U a) q) * v q) := by
      have hc : dotProduct (star v) ((choiMatrix Φ).mulVec v) =
          ∑ a : Fin N, (w a : ℂ) *
            (star (∑ p, star (vecOfMatrix (U a) p) * v p) *
              (∑ q, star (vecOfMatrix (U a) q) * v q)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hJ, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
        calc ∑ p, star (v p) * ∑ q, (∑ a, (w a : ℂ) * (vecOfMatrix (U a) p * star (vecOfMatrix (U a) q))) * v q
            = ∑ p, ∑ q, ∑ a, (w a : ℂ) * ((star (v p) * vecOfMatrix (U a) p) *
                (star (vecOfMatrix (U a) q) * v q)) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring
          _ = ∑ a, ∑ p, ∑ q, (w a : ℂ) * ((star (v p) * vecOfMatrix (U a) p) *
                (star (vecOfMatrix (U a) q) * v q)) := by
              calc ∑ p, ∑ q, ∑ a, _ = ∑ p, ∑ a, ∑ q, _ :=
                    Finset.sum_congr rfl fun p _ => Finset.sum_comm
                _ = ∑ a, ∑ p, ∑ q, _ := Finset.sum_comm
          _ = ∑ a, (w a : ℂ) *
                (star (∑ p, star (vecOfMatrix (U a) p) * v p) *
                  (∑ q, star (vecOfMatrix (U a) q) * v q)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [star_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => ?_
              simp only [star_mul', star_star]
              ring
      rw [hc, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [star_mul_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hquad_eq] at hquad
    ext a
    have hterm0 : w a * Complex.normSq (∑ q : Fin d × Fin d, star (vecOfMatrix (U a) q) * v q) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
        mul_nonneg (le_of_lt (hw_pos b)) (Complex.normSq_nonneg _))).mp hquad a (Finset.mem_univ a)
    have hns0 : Complex.normSq (∑ q : Fin d × Fin d, star (vecOfMatrix (U a) q) * v q) = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (hw_pos a))
    have h0 := Complex.normSq_eq_zero.mp hns0
    simpa [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h0
  have hMH_range : LinearMap.range Mᴴ.mulVecLin = W₂ := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      have hsum : Mᴴ.mulVecLin c = ∑ a : Fin N, c a • vecOfMatrix (U a) := by
        ext p
        simp [M, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      rw [hsum]
      exact Submodule.sum_mem W₂ fun a _ => Submodule.smul_mem W₂ _ (Submodule.subset_span ⟨a, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      refine ⟨Pi.single a 1, ?_⟩
      ext p
      simp only [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        Matrix.of_apply, star_star]
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hxa; simp [Pi.single_eq_of_ne hxa]
      · intro ha; exact absurd (Finset.mem_univ a) ha
  have hfin_W₂ : Module.finrank ℂ W₂ ≤ Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
    -- Conjugate-linear map v ↦ star v sends a basis of W₂ = range Mᴴ into a lin-indep family in range Mᵀ
    let bW := Module.finBasis ℂ W₂
    let f : Fin (Module.finrank ℂ W₂) → LinearMap.range Mᵀ.mulVecLin := fun k =>
      ⟨star (bW k).1, by
        have hmem : (bW k).1 ∈ LinearMap.range Mᴴ.mulVecLin := hMH_range.symm ▸ (bW k).2
        rcases hmem with ⟨c, hc⟩
        refine ⟨star c, ?_⟩
        ext p
        have hp := congrArg (fun v : Fin d × Fin d → ℂ => star (v p)) hc
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
          Matrix.conjTranspose_apply, Matrix.transpose_apply, star_sum, star_mul', mul_comm]
          using hp⟩
    have hf_li : LinearIndependent ℂ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum0 : ∑ k, star (g k) • (bW k).1 = 0 := by
        ext p
        have hp := congrArg (fun u : LinearMap.range Mᵀ.mulVecLin => star (u.1 p)) hg
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, star_sum, star_mul', f, Pi.star_apply, star_star, ZeroMemClass.coe_zero,
          Pi.zero_apply, star_zero] at hp ⊢
        exact hp
      have hsub0 : ∑ k, star (g k) • bW k = 0 := Subtype.ext (by simpa using hsum0)
      have hstar0 := (Fintype.linearIndependent_iff.mp bW.linearIndependent) (fun k => star (g k)) hsub0
      intro k
      simpa using congrArg star (hstar0 k)
    have hle_T : Module.finrank ℂ W₂ ≤ Mᵀ.rank := by
      simpa [Matrix.rank] using hf_li.fintype_card_le_finrank
    rw [Matrix.rank_transpose] at hle_T
    exact hle_T
  have hfin_le : Module.finrank ℂ W₂ ≤ Module.finrank ℂ W₁ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker (choiMatrix Φ).mulVecLin
    have h3 : Module.finrank ℂ (LinearMap.ker (choiMatrix Φ).mulVecLin) ≤
        Module.finrank ℂ (LinearMap.ker M.mulVecLin) := Submodule.finrank_mono hker_le
    change Module.finrank ℂ W₂ ≤ Module.finrank ℂ (LinearMap.range (choiMatrix Φ).mulVecLin)
    omega
  have hW₁_eq_W₂ : W₁ = W₂ := Submodule.eq_of_le_of_finrank_le hW₁_le_W₂ hfin_le
  -- Pull back W₁ = W₂ through vecOfMatrix
  have hmap_kraus : (krausSubspace Φ).map (vecOfMatrix (d := d)).toLinearMap = W₁ := by
    rw [krausSubspace, Submodule.map_span]
    have hset : (vecOfMatrix (d := d)).toLinearMap ''
        { A : Matrix (Fin d) (Fin d) ℂ |
          ∃ v : Fin d × Fin d → ℂ, (fun p => A p.1 p.2) = (choiMatrix Φ).mulVec v } =
        (W₁ : Set (Fin d × Fin d → ℂ)) := by
      ext y
      constructor
      · rintro ⟨A, ⟨v, hv⟩, rfl⟩
        exact ⟨v, hv.symm⟩
      · rintro ⟨v, rfl⟩
        exact ⟨vecOfMatrix.symm ((choiMatrix Φ).mulVecLin v),
          ⟨v, by simp [vecOfMatrix]⟩, by simp⟩
    rw [hset, Submodule.span_eq]
  have hmap_span : (Submodule.span ℂ (Set.range U)).map (vecOfMatrix (d := d)).toLinearMap = W₂ := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  exact Submodule.map_injective_of_injective (vecOfMatrix (d := d)).injective
    (by rw [hmap_kraus, hmap_span, hW₁_eq_W₂])

lemma choiRank_eq_finrank_krausSubspace {d N : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (_hdecomp : HasMixedUnitaryDecomp Φ N) :
    choiRank Φ = Module.finrank ℂ (krausSubspace Φ) := by
  have hmap : (krausSubspace Φ).map (vecOfMatrix (d := d)).toLinearMap =
      LinearMap.range (choiMatrix Φ).mulVecLin := by
    rw [krausSubspace, Submodule.map_span]
    have hset : (vecOfMatrix (d := d)).toLinearMap ''
        { A : Matrix (Fin d) (Fin d) ℂ |
          ∃ v : Fin d × Fin d → ℂ, (fun p => A p.1 p.2) = (choiMatrix Φ).mulVec v } =
        ((LinearMap.range (choiMatrix Φ).mulVecLin) : Set (Fin d × Fin d → ℂ)) := by
      ext y
      constructor
      · rintro ⟨A, ⟨v, hv⟩, rfl⟩; exact ⟨v, hv.symm⟩
      · rintro ⟨v, rfl⟩
        exact ⟨vecOfMatrix.symm ((choiMatrix Φ).mulVecLin v), ⟨v, by simp [vecOfMatrix]⟩, by simp⟩
    rw [hset, Submodule.span_eq]
  rw [choiRank, Matrix.rank, ← hmap]
  exact LinearEquiv.finrank_map_eq (vecOfMatrix (d := d)) (krausSubspace Φ)

lemma choiRank_le_length {d N : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hdecomp : HasMixedUnitaryDecomp Φ N) :
    choiRank Φ ≤ N := by
  rw [choiRank_eq_finrank_krausSubspace hdecomp]
  rcases hdecomp with ⟨w, U, hw_pos, _, _, hΦ⟩
  rw [krausSubspace_eq_span_range hw_pos hΦ]
  have hle := finrank_span_le_card (R := ℂ) (Set.range U)
  have hcard : (Set.range U).toFinset.card ≤ N := by
    calc (Set.range U).toFinset.card = (Finset.univ.image U).card := by
          congr 1; ext x; simp
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = N := Fintype.card_fin N
  exact hle.trans hcard

lemma pos_length_of_hasMixedUnitaryDecomp {d N : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (h : HasMixedUnitaryDecomp Φ N) : 0 < N := by
  rcases h with ⟨w, _, _, hw_sum, _, _⟩
  by_contra h0
  have hN : N = 0 := by omega
  subst hN
  simp at hw_sum

lemma exists_isMixedUnitaryRank {d : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hmu : IsMixedUnitaryChannel Φ) :
    ∃ N : ℕ, IsMixedUnitaryRank Φ N := by
  classical
  refine ⟨Nat.find hmu, Nat.find_spec hmu, fun M hM => Nat.find_min' hmu hM⟩

lemma isMixedUnitaryRank_unique {d N₁ N₂ : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (h1 : IsMixedUnitaryRank Φ N₁) (h2 : IsMixedUnitaryRank Φ N₂) : N₁ = N₂ :=
  le_antisymm (h1.2 N₂ h2.1) (h2.2 N₁ h1.1)

/-! ### Section 3: Channel symmetries (left unitary multiplication & unitary conjugation) -/

/-- Left-multiplying the Kraus operators by a fixed unitary `U₀`: `X ↦ U₀ * Φ(X) * U₀ᴴ`. -/
def leftMulChannel {d : ℕ} (U₀ : Matrix (Fin d) (Fin d) ℂ)
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ :=
  fun X => U₀ * Φ X * U₀ᴴ

/-- Conjugating both input and output by a fixed unitary `W`: `X ↦ Wᴴ * Φ(W * X * Wᴴ) * W`. -/
def conjChannel {d : ℕ} (W : Matrix (Fin d) (Fin d) ℂ)
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ :=
  fun X => Wᴴ * Φ (W * X * Wᴴ) * W

lemma hasMixedUnitaryDecomp_leftMulChannel_iff {d N : ℕ}
    {U₀ : Matrix (Fin d) (Fin d) ℂ} (hU₀ : IsUnitary U₀)
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ} :
    HasMixedUnitaryDecomp (leftMulChannel U₀ Φ) N ↔ HasMixedUnitaryDecomp Φ N := by
  constructor
  · rintro ⟨w, V, hw_pos, hw_sum, hV, hEq⟩
    refine ⟨w, fun a => U₀ᴴ * V a, hw_pos, hw_sum, fun a => hU₀.conjTranspose.mul (hV a), ?_⟩
    intro X
    have hX := congrArg (fun M => U₀ᴴ * M * U₀) (hEq X)
    have hlhs : U₀ᴴ * leftMulChannel U₀ Φ X * U₀ = Φ X := by
      calc U₀ᴴ * (U₀ * Φ X * U₀ᴴ) * U₀ = (U₀ᴴ * U₀) * Φ X * (U₀ᴴ * U₀) := by simp [Matrix.mul_assoc]
        _ = Φ X := by rw [hU₀.2, Matrix.one_mul, Matrix.mul_one]
    rw [hlhs] at hX
    rw [hX, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · rintro ⟨w, U, hw_pos, hw_sum, hU, hEq⟩
    refine ⟨w, fun a => U₀ * U a, hw_pos, hw_sum, fun a => hU₀.mul (hU a), ?_⟩
    intro X
    simp only [leftMulChannel, hEq X, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma krausSubspace_leftMulChannel {d N : ℕ}
    {U₀ : Matrix (Fin d) (Fin d) ℂ} (hU₀ : IsUnitary U₀)
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hdecomp : HasMixedUnitaryDecomp Φ N) :
    krausSubspace (leftMulChannel U₀ Φ) =
      (krausSubspace Φ).map (LinearMap.mulLeft ℂ U₀) := by
  rcases hdecomp with ⟨w, U, hw_pos, hw_sum, hU, hEq⟩
  have hL : HasMixedUnitaryDecomp (leftMulChannel U₀ Φ) N :=
    (hasMixedUnitaryDecomp_leftMulChannel_iff hU₀).mpr ⟨w, U, hw_pos, hw_sum, hU, hEq⟩
  have hEq' : ∀ X, leftMulChannel U₀ Φ X =
      ∑ a : Fin N, (w a : ℂ) • ((U₀ * U a) * X * (U₀ * U a)ᴴ) := by
    intro X
    simp only [leftMulChannel, hEq X, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [krausSubspace_eq_span_range hw_pos hEq', krausSubspace_eq_span_range hw_pos hEq,
    Submodule.map_span, ← Set.range_comp]
  rfl

lemma choiRank_leftMulChannel {d : ℕ}
    {U₀ : Matrix (Fin d) (Fin d) ℂ} (hU₀ : IsUnitary U₀)
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hmu : IsMixedUnitaryChannel Φ) :
    choiRank (leftMulChannel U₀ Φ) = choiRank Φ := by
  rcases hmu with ⟨N, hdecomp⟩
  have hL := (hasMixedUnitaryDecomp_leftMulChannel_iff hU₀).mpr hdecomp
  rw [choiRank_eq_finrank_krausSubspace hL, choiRank_eq_finrank_krausSubspace hdecomp,
    krausSubspace_leftMulChannel hU₀ hdecomp]
  exact (Submodule.equivMapOfInjective (LinearMap.mulLeft ℂ U₀) hU₀.left_mul_injective
    (krausSubspace Φ)).symm.finrank_eq

lemma operatorSystem_leftMulChannel {d : ℕ}
    {U₀ : Matrix (Fin d) (Fin d) ℂ} (hU₀ : IsUnitary U₀)
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hmu : IsMixedUnitaryChannel Φ) :
    operatorSystem (leftMulChannel U₀ Φ) = operatorSystem Φ := by
  rcases hmu with ⟨N, hdecomp⟩
  simp only [operatorSystem, krausSubspace_leftMulChannel hU₀ hdecomp]
  congr 1
  ext Z
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, _, ⟨Y, hY, rfl⟩, rfl⟩
    refine ⟨X, hX, Y, hY, ?_⟩
    simp only [LinearMap.mulLeft_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₀ᴴ U₀ Y, hU₀.2, Matrix.one_mul]
  · rintro ⟨X, hX, Y, hY, rfl⟩
    refine ⟨U₀ * X, ⟨X, hX, rfl⟩, U₀ * Y, ⟨Y, hY, rfl⟩, ?_⟩
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₀ᴴ U₀ Y, hU₀.2, Matrix.one_mul]

lemma operatorSystemDim_leftMulChannel {d : ℕ}
    {U₀ : Matrix (Fin d) (Fin d) ℂ} (hU₀ : IsUnitary U₀)
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hmu : IsMixedUnitaryChannel Φ) :
    operatorSystemDim (leftMulChannel U₀ Φ) = operatorSystemDim Φ := by
  rw [operatorSystemDim, operatorSystemDim, operatorSystem_leftMulChannel hU₀ hmu]

lemma hasMixedUnitaryDecomp_conjChannel_iff {d N : ℕ}
    {W : Matrix (Fin d) (Fin d) ℂ} (hW : IsUnitary W)
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ} :
    HasMixedUnitaryDecomp (conjChannel W Φ) N ↔ HasMixedUnitaryDecomp Φ N := by
  constructor
  · rintro ⟨w, V, hw_pos, hw_sum, hV, hEq⟩
    refine ⟨w, fun a => W * V a * Wᴴ, hw_pos, hw_sum,
      fun a => (hW.mul (hV a)).mul hW.conjTranspose, ?_⟩
    intro X
    have hX := congrArg (fun M => W * M * Wᴴ) (hEq (Wᴴ * X * W))
    have harg : W * (Wᴴ * X * W) * Wᴴ = X := by
      simp only [Matrix.mul_assoc, hW.1, Matrix.mul_one]
      rw [← Matrix.mul_assoc W Wᴴ, hW.1, Matrix.one_mul]
    simp only [conjChannel, harg] at hX
    have hlhs : W * (Wᴴ * Φ X * W) * Wᴴ = Φ X := by
      simp only [Matrix.mul_assoc, hW.1, Matrix.mul_one]
      rw [← Matrix.mul_assoc W Wᴴ, hW.1, Matrix.one_mul]
    rw [hlhs] at hX
    rw [hX, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  · rintro ⟨w, U, hw_pos, hw_sum, hU, hEq⟩
    refine ⟨w, fun a => Wᴴ * U a * W, hw_pos, hw_sum,
      fun a => (hW.conjTranspose.mul (hU a)).mul hW, ?_⟩
    intro X
    simp only [conjChannel, hEq (W * X * Wᴴ), Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Unitary conjugation linear equivalence `X ↦ Wᴴ * X * W` on `M_d(ℂ)`. -/
def conjLinEquiv {d : ℕ} (W : Matrix (Fin d) (Fin d) ℂ) (hW : IsUnitary W) :
    Matrix (Fin d) (Fin d) ℂ ≃ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X := Wᴴ * X * W
  invFun Y := W * Y * Wᴴ
  left_inv X := by
    simp only [Matrix.mul_assoc, hW.1, Matrix.mul_one]
    rw [← Matrix.mul_assoc W Wᴴ, hW.1, Matrix.one_mul]
  right_inv Y := by
    simp only [Matrix.mul_assoc, hW.2, Matrix.mul_one]
    rw [← Matrix.mul_assoc Wᴴ W, hW.2, Matrix.one_mul]
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

lemma krausSubspace_conjChannel {d N : ℕ}
    {W : Matrix (Fin d) (Fin d) ℂ} (hW : IsUnitary W)
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hdecomp : HasMixedUnitaryDecomp Φ N) :
    krausSubspace (conjChannel W Φ) =
      (krausSubspace Φ).map (conjLinEquiv W hW : _ →ₗ[ℂ] _) := by
  rcases hdecomp with ⟨w, U, hw_pos, hw_sum, hU, hEq⟩
  have hEq' : ∀ X, conjChannel W Φ X =
      ∑ a : Fin N, (w a : ℂ) • ((Wᴴ * U a * W) * X * (Wᴴ * U a * W)ᴴ) := by
    intro X
    simp only [conjChannel, hEq (W * X * Wᴴ), Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [krausSubspace_eq_span_range hw_pos hEq', krausSubspace_eq_span_range hw_pos hEq,
    Submodule.map_span, ← Set.range_comp]
  rfl

lemma choiRank_conjChannel {d : ℕ}
    {W : Matrix (Fin d) (Fin d) ℂ} (hW : IsUnitary W)
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hmu : IsMixedUnitaryChannel Φ) :
    choiRank (conjChannel W Φ) = choiRank Φ := by
  rcases hmu with ⟨N, hdecomp⟩
  have hC := (hasMixedUnitaryDecomp_conjChannel_iff hW).mpr hdecomp
  rw [choiRank_eq_finrank_krausSubspace hC, choiRank_eq_finrank_krausSubspace hdecomp,
    krausSubspace_conjChannel hW hdecomp]
  exact LinearEquiv.finrank_map_eq (conjLinEquiv W hW) (krausSubspace Φ)

lemma operatorSystem_conjChannel {d : ℕ}
    {W : Matrix (Fin d) (Fin d) ℂ} (hW : IsUnitary W)
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hmu : IsMixedUnitaryChannel Φ) :
    operatorSystem (conjChannel W Φ) =
      (operatorSystem Φ).map (conjLinEquiv W hW : _ →ₗ[ℂ] _) := by
  rcases hmu with ⟨N, hdecomp⟩
  rw [operatorSystem, operatorSystem, Submodule.map_span, krausSubspace_conjChannel hW hdecomp]
  congr 1
  ext Z
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, _, ⟨Y, hY, rfl⟩, rfl⟩
    refine ⟨Xᴴ * Y, ⟨X, hX, Y, hY, rfl⟩, ?_⟩
    simp only [conjLinEquiv, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᴴ, hW.1, Matrix.one_mul]
  · rintro ⟨_, ⟨X, hX, Y, hY, rfl⟩, rfl⟩
    refine ⟨Wᴴ * X * W, ⟨X, hX, rfl⟩, Wᴴ * Y * W, ⟨Y, hY, rfl⟩, ?_⟩
    simp only [conjLinEquiv, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᴴ, hW.1, Matrix.one_mul]

lemma operatorSystemDim_conjChannel {d : ℕ}
    {W : Matrix (Fin d) (Fin d) ℂ} (hW : IsUnitary W)
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hmu : IsMixedUnitaryChannel Φ) :
    operatorSystemDim (conjChannel W Φ) = operatorSystemDim Φ := by
  rw [operatorSystemDim, operatorSystemDim, operatorSystem_conjChannel hW hmu]
  exact LinearEquiv.finrank_map_eq (conjLinEquiv W hW) (operatorSystem Φ)

/-- Normalize a mixed-unitary channel by left multiplication by a unitary `U₀` chosen as the
adjoint of a support unitary. The normalized channel has the same Choi rank, operator-system
dimension and feasible lengths, and has a decomposition containing the identity. -/
lemma exists_normalized_decomp {d : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hmu : IsMixedUnitaryChannel Φ) :
    ∃ (U₀ : Matrix (Fin d) (Fin d) ℂ),
      IsUnitary U₀ ∧
      let Φ' := leftMulChannel U₀ Φ
      (1 : Matrix (Fin d) (Fin d) ℂ) ∈ krausSubspace Φ' ∧
      choiRank Φ' = choiRank Φ ∧
      operatorSystemDim Φ' = operatorSystemDim Φ ∧
      (∀ N, HasMixedUnitaryDecomp Φ' N ↔ HasMixedUnitaryDecomp Φ N) ∧
      ∃ (M : ℕ) (w : Fin M → ℝ) (U : Fin M → Matrix (Fin d) (Fin d) ℂ),
        (∀ a, 0 < w a) ∧ (∑ a, w a = 1) ∧ (∀ a, IsUnitary (U a)) ∧
        (∃ a₀, U a₀ = 1) ∧
        (∀ X, Φ' X = ∑ a, (w a : ℂ) • (U a * X * (U a)ᴴ)) := by
  rcases hmu with ⟨M, w, U, hw_pos, hw_sum, hU, hΦ⟩
  have hM_pos : 0 < M := pos_length_of_hasMixedUnitaryDecomp ⟨w, U, hw_pos, hw_sum, hU, hΦ⟩
  let a₀ : Fin M := ⟨0, hM_pos⟩
  let U₀ := (U a₀)ᴴ
  have hU₀ : IsUnitary U₀ := (hU a₀).conjTranspose
  have hmu' : IsMixedUnitaryChannel Φ := ⟨M, w, U, hw_pos, hw_sum, hU, hΦ⟩
  refine ⟨U₀, hU₀, ?_, choiRank_leftMulChannel hU₀ hmu',
    operatorSystemDim_leftMulChannel hU₀ hmu',
    fun N => hasMixedUnitaryDecomp_leftMulChannel_iff hU₀,
    M, w, fun a => U₀ * U a, hw_pos, hw_sum, fun a => hU₀.mul (hU a), ⟨a₀, (hU a₀).2⟩, ?_⟩
  · have hEq' : ∀ X, leftMulChannel U₀ Φ X =
        ∑ a : Fin M, (w a : ℂ) • ((U₀ * U a) * X * (U₀ * U a)ᴴ) := by
      intro X
      simp only [leftMulChannel, hΦ X, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [krausSubspace_eq_span_range hw_pos hEq']
    refine Submodule.subset_span ⟨a₀, (hU a₀).2⟩
  · intro X
    simp only [leftMulChannel, hΦ X, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- From a finite spanning family of unitaries containing `1` for a 3-dimensional subspace `L`,
extract a basis `{1, U, V}` of `L` consisting of unitaries. -/
lemma exists_unitary_basis_three {d M : ℕ}
    {U : Fin M → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ a, IsUnitary (U a))
    (h1 : ∃ a₀, U a₀ = 1)
    (hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range U)) = 3) :
    ∃ (U₁ U₂ : Matrix (Fin d) (Fin d) ℂ),
      IsUnitary U₁ ∧ IsUnitary U₂ ∧
      LinearIndependent ℂ ![ (1 : Matrix (Fin d) (Fin d) ℂ), U₁, U₂ ] ∧
      Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), U₁, U₂} : Set _) =
        Submodule.span ℂ (Set.range U) := by
  classical
  let L := Submodule.span ℂ (Set.range U)
  have h1_mem : (1 : Matrix (Fin d) (Fin d) ℂ) ∈ L := by
    rcases h1 with ⟨a₀, ha₀⟩
    exact Submodule.subset_span ⟨a₀, ha₀⟩
  have hdimL : Module.finrank ℂ L = 3 := hdim
  have h1_ne : (1 : Matrix (Fin d) (Fin d) ℂ) ≠ 0 := by
    intro h0
    have hsub : L = ⊥ := by
      rw [eq_bot_iff]
      intro A _
      have : A = A * 1 := (Matrix.mul_one A).symm
      rw [h0, Matrix.mul_zero] at this
      exact this
    rw [hsub, finrank_bot] at hdimL
    omega
  -- Pick U₁ ∈ range U outside span {1}
  have hex1 : ∃ a₁ : Fin M, U a₁ ∉ Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ)} : Set _) := by
    by_contra hall
    push Not at hall
    have hle : L ≤ Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ)} : Set _) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact hall a
    have hfin := Submodule.finrank_mono hle
    have h1fin : Module.finrank ℂ (Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ)} : Set _)) ≤ 1 := by
      have := finrank_span_le_card (R := ℂ) ({(1 : Matrix (Fin d) (Fin d) ℂ)} : Set _)
      simpa using this
    omega
  rcases hex1 with ⟨a₁, ha₁⟩
  -- Pick U₂ ∈ range U outside span {1, U a₁}
  have hex2 : ∃ a₂ : Fin M, U a₂ ∉ Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), U a₁} : Set _) := by
    by_contra hall
    push Not at hall
    have hle : L ≤ Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), U a₁} : Set _) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact hall a
    have hfin := Submodule.finrank_mono hle
    have h2fin : Module.finrank ℂ (Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), U a₁} : Set _)) ≤ 2 := by
      have := finrank_span_le_card (R := ℂ) ({(1 : Matrix (Fin d) (Fin d) ℂ), U a₁} : Set _)
      have hcard : ({(1 : Matrix (Fin d) (Fin d) ℂ), U a₁} : Set _).toFinset.card ≤ 2 := by
        calc ({(1 : Matrix (Fin d) (Fin d) ℂ), U a₁} : Set _).toFinset.card
            = ({(1 : Matrix (Fin d) (Fin d) ℂ), U a₁} : Finset _).card := by
              congr 1; ext x; simp
          _ ≤ 2 := Finset.card_le_two
      exact this.trans hcard
    omega
  rcases hex2 with ⟨a₂, ha₂⟩
  have hli : LinearIndependent ℂ ![ (1 : Matrix (Fin d) (Fin d) ℂ), U a₁, U a₂ ] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + g 1 • U a₁ + g 2 • U a₂ = 0 := by
      simpa [Fin.sum_univ_three] using hg
    have hg2 : g 2 = 0 := by
      by_contra h2
      have hmem : U a₂ ∈ Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), U a₁} : Set _) := by
        have heq : U a₂ = (-(g 0 / g 2)) • (1 : Matrix (Fin d) (Fin d) ℂ) +
            (-(g 1 / g 2)) • U a₁ := by
          ext i j
          have := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hg'
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
          field_simp [h2]
          linear_combination this
        rw [heq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      exact ha₂ hmem
    rw [hg2, zero_smul, add_zero] at hg'
    have hg1 : g 1 = 0 := by
      by_contra h1'
      have hmem : U a₁ ∈ Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ)} : Set _) := by
        have heq : U a₁ = (-(g 0 / g 1)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          ext i j
          have := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hg'
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
          field_simp [h1']
          linear_combination this
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      exact ha₁ hmem
    rw [hg1, zero_smul, add_zero] at hg'
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hg').resolve_right h1_ne
    intro i; fin_cases i <;> assumption
  refine ⟨U a₁, U a₂, hU a₁, hU a₂, hli, ?_⟩
  have hle : Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), U a₁, U a₂} : Set _) ≤ L := by
    rw [Submodule.span_le]
    rintro A (rfl | rfl | rfl)
    · exact h1_mem
    · exact Submodule.subset_span ⟨a₁, rfl⟩
    · exact Submodule.subset_span ⟨a₂, rfl⟩
  have hrange : Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), U a₁, U a₂ ] =
      {(1 : Matrix (Fin d) (Fin d) ℂ), U a₁, U a₂} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩; fin_cases y <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hfin : Module.finrank ℂ
      (Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), U a₁, U a₂} : Set _)) = 3 := by
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_le hle (by omega)

/-! ### Section 4: Hermitian real subspace, `opSysMap`, and real/complex rank equality -/

/-- The real subspace of `r × r` Hermitian complex matrices. -/
def hermSubmodule (r : ℕ) : Submodule ℝ (Matrix (Fin r) (Fin r) ℂ) where
  carrier := { H | Hᴴ = H }
  add_mem' := fun {A B} hA hB => by
    change (A + B)ᴴ = A + B
    rw [Matrix.conjTranspose_add, hA, hB]
  zero_mem' := by change (0 : Matrix (Fin r) (Fin r) ℂ)ᴴ = 0; simp
  smul_mem' := fun c {A} hA => by
    change (c • A)ᴴ = c • A
    rw [real_smul_matrix_eq_complex_smul, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hA]

/-- Compute the real dimension of `hermSubmodule r` by the real-linear isomorphism
`(A, B) ↦ A + iB` from two copies of the Hermitian subspace onto the complex matrices. -/
lemma finrank_hermSubmodule (r : ℕ) : Module.finrank ℝ (hermSubmodule r) = r ^ 2 := by
  -- Use the direct sum decomposition M_r(ℂ) = hermSubmodule r ⊕ I • hermSubmodule r
  let f : hermSubmodule r × hermSubmodule r →ₗ[ℝ] Matrix (Fin r) (Fin r) ℂ :=
    { toFun := fun p => p.1.1 + Complex.I • p.2.1
      map_add' := fun p q => by ext i j; simp; ring
      map_smul' := fun c p => by
        ext i j; simp [Complex.real_smul]; ring }
  have hf_bij : Function.Bijective f := by
    constructor
    · intro p q hpq
      have hH : (p.1.1 - q.1.1) + Complex.I • (p.2.1 - q.2.1) = 0 := by
        ext i j
        have := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M i j) hpq
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul] at this
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply]
        linear_combination this
      have hH' := congrArg Matrix.conjTranspose hH
      have hp1 : p.1.1ᴴ = p.1.1 := p.1.2
      have hq1 : q.1.1ᴴ = q.1.1 := q.1.2
      have hp2 : p.2.1ᴴ = p.2.1 := p.2.2
      have hq2 : q.2.1ᴴ = q.2.1 := q.2.2
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_zero, hp1, hq1, hp2, hq2, Complex.star_def,
        Complex.conj_I] at hH'
      have h1 : p.1.1 = q.1.1 := by
        ext i j
        have e1 := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M i j) hH
        have e2 := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M i j) hH'
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply] at e1 e2
        have : (2 : ℂ) * (p.1.1 i j - q.1.1 i j) = 0 := by linear_combination e1 + e2
        have : p.1.1 i j - q.1.1 i j = 0 := (mul_eq_zero.mp this).resolve_left (by norm_num)
        exact sub_eq_zero.mp this
      have h2 : p.2.1 = q.2.1 := by
        ext i j
        have e1 := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M i j) hH
        have e2 := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M i j) hH'
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply] at e1 e2
        have : (2 * Complex.I) * (p.2.1 i j - q.2.1 i j) = 0 := by linear_combination e1 - e2
        have : p.2.1 i j - q.2.1 i j = 0 :=
          (mul_eq_zero.mp this).resolve_left (by simp [Complex.I_ne_zero])
        exact sub_eq_zero.mp this
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · intro M
      let A : Matrix (Fin r) (Fin r) ℂ := ((2 : ℂ)⁻¹) • (M + Mᴴ)
      let B : Matrix (Fin r) (Fin r) ℂ := (-(Complex.I / 2)) • (M - Mᴴ)
      have hA : A ∈ hermSubmodule r := by
        show Aᴴ = A
        ext i j
        simp only [A, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_conjTranspose, Matrix.smul_apply, Matrix.add_apply,
          Complex.star_def, map_inv₀, map_ofNat]
        ring
      have hB : B ∈ hermSubmodule r := by
        show Bᴴ = B
        ext i j
        simp only [B, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_conjTranspose, Matrix.smul_apply, Matrix.sub_apply,
          Complex.star_def, map_neg, map_div₀, Complex.conj_I, map_ofNat]
        ring
      refine ⟨(⟨A, hA⟩, ⟨B, hB⟩), ?_⟩
      ext i j
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, A, B, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(M i j - (Mᴴ) i j) / 2 * hI2
  let e : (hermSubmodule r × hermSubmodule r) ≃ₗ[ℝ] Matrix (Fin r) (Fin r) ℂ :=
    LinearEquiv.ofBijective f hf_bij
  have hfin_prod := e.finrank_eq
  rw [Module.finrank_prod] at hfin_prod
  have hfin_mat : Module.finrank ℝ (Matrix (Fin r) (Fin r) ℂ) = 2 * r ^ 2 := by
    have h1 := Module.finrank_mul_finrank ℝ ℂ (Matrix (Fin r) (Fin r) ℂ)
    rw [Complex.finrank_real_complex, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self] at h1
    nlinarith
  omega

/-- For any star-preserving `ℂ`-linear map `T : M_r(ℂ) →ₗ[ℂ] M_d(ℂ)`, the real rank of its
restriction to `hermSubmodule r` equals the complex rank of `T`. -/
lemma finrank_real_herm_image_eq_complex_range {r d : ℕ}
    (T : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hstar : ∀ H, (T H)ᴴ = T Hᴴ) :
    Module.finrank ℝ ((hermSubmodule r).map (T.restrictScalars ℝ)) =
      Module.finrank ℂ (LinearMap.range T) := by
  let U_R : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) := (hermSubmodule r).map (T.restrictScalars ℝ)
  let V_C : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) := LinearMap.range T
  -- Every element of U_R is Hermitian and lies in V_C
  have hU_herm : ∀ A ∈ U_R, Aᴴ = A := by
    rintro _ ⟨H, hH, rfl⟩
    change (T H)ᴴ = T H
    rw [hstar H, hH]
  have hU_sub : ∀ A ∈ U_R, A ∈ V_C := by
    rintro _ ⟨H, _, rfl⟩
    exact ⟨H, rfl⟩
  -- Bijection U_R × U_R ≃ₗ[ℝ] V_C via (A, B) ↦ A + I • B
  let f : U_R × U_R →ₗ[ℝ] V_C :=
    { toFun := fun p => ⟨p.1.1 + Complex.I • p.2.1,
        Submodule.add_mem V_C (hU_sub _ p.1.2) (Submodule.smul_mem V_C _ (hU_sub _ p.2.2))⟩
      map_add' := fun p q => by ext i j; simp; ring
      map_smul' := fun c p => by ext i j; simp [Complex.real_smul]; ring }
  have hf_bij : Function.Bijective f := by
    constructor
    · intro p q hpq
      have hH : (p.1.1 - q.1.1) + Complex.I • (p.2.1 - q.2.1) = 0 := by
        ext i j
        have := congrArg (fun u : V_C => u.1 i j) hpq
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul] at this
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply]
        linear_combination this
      have hH' := congrArg Matrix.conjTranspose hH
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_zero, hU_herm _ p.1.2, hU_herm _ q.1.2, hU_herm _ p.2.2,
        hU_herm _ q.2.2, Complex.star_def, Complex.conj_I] at hH'
      have h1 : p.1.1 = q.1.1 := by
        ext i j
        have e1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hH
        have e2 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hH'
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply] at e1 e2
        have : (2 : ℂ) * (p.1.1 i j - q.1.1 i j) = 0 := by linear_combination e1 + e2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
      have h2 : p.2.1 = q.2.1 := by
        ext i j
        have e1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hH
        have e2 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hH'
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply] at e1 e2
        have : (2 * Complex.I) * (p.2.1 i j - q.2.1 i j) = 0 := by linear_combination e1 - e2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by simp [Complex.I_ne_zero]))
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · rintro ⟨Z, ⟨H, rfl⟩⟩
      let A : Matrix (Fin r) (Fin r) ℂ := ((2 : ℂ)⁻¹) • (H + Hᴴ)
      let B : Matrix (Fin r) (Fin r) ℂ := (-(Complex.I / 2)) • (H - Hᴴ)
      have hA : A ∈ hermSubmodule r := by
        show Aᴴ = A
        ext i j
        simp only [A, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_conjTranspose, Matrix.smul_apply, Matrix.add_apply,
          Complex.star_def, map_inv₀, map_ofNat]
        ring
      have hB : B ∈ hermSubmodule r := by
        show Bᴴ = B
        ext i j
        simp only [B, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_conjTranspose, Matrix.smul_apply, Matrix.sub_apply,
          Complex.star_def, map_neg, map_div₀, Complex.conj_I, map_ofNat]
        ring
      have hH_eq : A + Complex.I • B = H := by
        ext i j
        simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination -(H i j - (Hᴴ) i j) / 2 * hI2
      refine ⟨(⟨T A, ⟨A, hA, rfl⟩⟩, ⟨T B, ⟨B, hB, rfl⟩⟩), ?_⟩
      apply Subtype.ext
      change T A + Complex.I • T B = T H
      rw [← map_smul, ← map_add, hH_eq]
  let e : (U_R × U_R) ≃ₗ[ℝ] V_C := LinearEquiv.ofBijective f hf_bij
  have h1 := e.finrank_eq
  rw [Module.finrank_prod] at h1
  have h2 := Module.finrank_mul_finrank ℝ ℂ V_C
  rw [Complex.finrank_real_complex] at h2
  change Module.finrank ℝ U_R = Module.finrank ℂ V_C
  omega

/-- The star-preserving operator-system map `H ↦ ∑_{i,j} H_{j,i} • (E_iᴴ * E_j)`. -/
def opSysMap {d r : ℕ} (E : Fin r → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun H := ∑ i : Fin r, ∑ j : Fin r, H j i • ((E i)ᴴ * E j)
  map_add' H₁ H₂ := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c H := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

lemma opSysMap_conjTranspose {d r : ℕ} (E : Fin r → Matrix (Fin d) (Fin d) ℂ)
    (H : Matrix (Fin r) (Fin r) ℂ) :
    (opSysMap E H)ᴴ = opSysMap E Hᴴ := by
  simp only [opSysMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

lemma opSysMap_vecMulVec {d r : ℕ} (E : Fin r → Matrix (Fin d) (Fin d) ℂ) (c : Fin r → ℂ) :
    opSysMap E (Matrix.vecMulVec c (star c)) =
      (∑ i : Fin r, c i • E i)ᴴ * (∑ j : Fin r, c j • E j) := by
  simp only [opSysMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

lemma range_opSysMap_eq_operatorSystem {d r : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    {E : Fin r → Matrix (Fin d) (Fin d) ℂ}
    (hspan : Submodule.span ℂ (Set.range E) = krausSubspace Φ) :
    LinearMap.range (opSysMap E) = operatorSystem Φ := by
  apply le_antisymm
  · rintro _ ⟨H, rfl⟩
    dsimp [opSysMap]
    refine Submodule.sum_mem (operatorSystem Φ) fun i _ =>
      Submodule.sum_mem (operatorSystem Φ) fun j _ => ?_
    refine Submodule.smul_mem (operatorSystem Φ) _ (Submodule.subset_span ?_)
    exact ⟨E i, hspan ▸ Submodule.subset_span ⟨i, rfl⟩,
      E j, hspan ▸ Submodule.subset_span ⟨j, rfl⟩, rfl⟩
  · rw [operatorSystem, Submodule.span_le]
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    rw [← hspan] at hX hY
    rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp hX with ⟨a, rfl⟩
    rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp hY with ⟨b, rfl⟩
    refine ⟨Matrix.vecMulVec b (star a), ?_⟩
    simp only [opSysMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

/-! ### Section 5: Carathéodory reduction & Theorem 1 (`N ≤ r² - s + 1`) -/

/-- Real Carathéodory support reduction for atoms `v a` in a finite-dimensional real subspace `K_sub`
whose image under a real linear functional/map `L` is constantly nonzero (`L (v a) = y₀ ≠ 0`). -/
lemma caratheodory_subspace_const_map {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {K : ℕ} (S : Submodule ℝ V) [Module.Finite ℝ S] (hS : Module.finrank ℝ S ≤ K)
    (L : V →ₗ[ℝ] W) (y₀ : W) (hy₀ : y₀ ≠ 0)
    {M : ℕ} (w : Fin M → ℝ) (v : Fin M → V)
    (hw_pos : ∀ a, 0 < w a) (hw_sum : ∑ a : Fin M, w a = 1)
    (hmem : ∀ a, v a ∈ S) (hL : ∀ a, L (v a) = y₀) :
    ∃ (N : ℕ) (w' : Fin N → ℝ) (f : Fin N → Fin M),
      N ≤ K ∧
      (∀ b, 0 < w' b) ∧
      (∑ b : Fin N, w' b = 1) ∧
      ∑ b : Fin N, w' b • v (f b) = ∑ a : Fin M, w a • v a := by
  classical
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hMK : M ≤ K
    · exact ⟨M, w, id, hMK, hw_pos, hw_sum, rfl⟩
    · push Not at hMK
      let g : Fin M → S := fun a => ⟨v a, hmem a⟩
      have hnotli : ¬ LinearIndependent ℝ g := by
        intro hli
        have hle := hli.fintype_card_le_finrank
        simp only [Fintype.card_fin] at hle
        omega
      rw [Fintype.linearIndependent_iff] at hnotli
      push Not at hnotli
      rcases hnotli with ⟨γ, hγ_sum, a_nz, ha_nz⟩
      have hγ_V : ∑ a : Fin M, γ a • v a = 0 := by
        have := congrArg (fun u : S => (u : V)) hγ_sum
        simpa [g] using this
      have hγ_coeff_sum : ∑ a : Fin M, γ a = 0 := by
        have h0 : L (∑ a : Fin M, γ a • v a) = 0 := by rw [hγ_V, map_zero]
        rw [map_sum] at h0
        have h1 : ∑ a : Fin M, L (γ a • v a) = (∑ a : Fin M, γ a) • y₀ := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun a _ => by rw [map_smul, hL a]
        rw [h1] at h0
        exact (smul_eq_zero.mp h0).resolve_right hy₀
      have hex_pos : ∃ a : Fin M, 0 < γ a := by
        by_contra hno
        push Not at hno
        have hall0 : ∀ a ∈ (Finset.univ : Finset (Fin M)), γ a = 0 :=
          (Finset.sum_eq_zero_iff_of_nonpos (fun a _ => hno a)).mp hγ_coeff_sum
        exact ha_nz (hall0 a_nz (Finset.mem_univ _))
      let P : Finset (Fin M) := Finset.univ.filter fun a => 0 < γ a
      have hP : P.Nonempty := by
        rcases hex_pos with ⟨a, ha⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
      rcases Finset.exists_min_image P (fun a => w a / γ a) hP with ⟨a₀, ha₀P, ha₀_min⟩
      have hγ₀_pos : 0 < γ a₀ := (Finset.mem_filter.mp ha₀P).2
      let θ : ℝ := w a₀ / γ a₀
      let w' : Fin M → ℝ := fun a => w a - θ * γ a
      have hw'_a₀ : w' a₀ = 0 := by
        dsimp [w', θ]; field_simp [ne_of_gt hγ₀_pos]; ring
      have hw'_nonneg : ∀ a : Fin M, 0 ≤ w' a := by
        intro a
        by_cases hγa : 0 < γ a
        · have hle : θ ≤ w a / γ a := ha₀_min a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγa⟩)
          have hmul : θ * γ a ≤ w a := (le_div_iff₀ hγa).mp hle
          dsimp [w']; linarith
        · push Not at hγa
          have hθ_pos : 0 < θ := div_pos (hw_pos a₀) hγ₀_pos
          dsimp [w']; nlinarith [hw_pos a]
      have hw'_sum : ∑ a : Fin M, w' a = 1 := by
        simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, hγ_coeff_sum,
          mul_zero, sub_zero]
      have hw'_eq : ∑ a : Fin M, w' a • v a = ∑ a : Fin M, w a • v a := by
        have hsub : ∑ a : Fin M, w' a • v a =
            (∑ a : Fin M, w a • v a) - θ • ∑ a : Fin M, γ a • v a := by
          simp_rw [w', sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
        rw [hsub, hγ_V, smul_zero, sub_zero]
      let T : Finset (Fin M) := Finset.univ.filter fun a => 0 < w' a
      have ha₀_not_T : a₀ ∉ T := by simp [T, hw'_a₀]
      have hT_lt : T.card < M := by
        have hss : T ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun heq => ha₀_not_T (heq ▸ Finset.mem_univ a₀)⟩
        simpa using Finset.card_lt_card hss
      let eT : Fin T.card ≃ { a : Fin M // a ∈ T } := (Finset.equivFin T).symm
      have hw'_zero : ∀ a : Fin M, a ∉ T → w' a = 0 := fun a ha =>
        le_antisymm (not_lt.mp (by simpa [T] using ha)) (hw'_nonneg a)
      have hsum_T : ∑ b : Fin T.card, w' (eT b).val = 1 := by
        rw [← hw'_sum]
        calc ∑ b : Fin T.card, w' (eT b).val
            = ∑ a : { a : Fin M // a ∈ T }, w' a.val := Fintype.sum_equiv eT _ _ (fun _ => rfl)
          _ = ∑ a ∈ T, w' a := Finset.sum_coe_sort T w'
          _ = ∑ a : Fin M, w' a :=
              Finset.sum_subset (Finset.subset_univ T) (fun a _ ha => hw'_zero a ha)
      have hvec_T : ∑ b : Fin T.card, w' (eT b).val • v (eT b).val = ∑ a : Fin M, w a • v a := by
        rw [← hw'_eq]
        calc ∑ b : Fin T.card, w' (eT b).val • v (eT b).val
            = ∑ a : { a : Fin M // a ∈ T }, w' a.val • v a.val :=
              Fintype.sum_equiv eT _ _ (fun _ => rfl)
          _ = ∑ a ∈ T, w' a • v a := Finset.sum_coe_sort T (fun a => w' a • v a)
          _ = ∑ a : Fin M, w' a • v a :=
              Finset.sum_subset (Finset.subset_univ T)
                (fun a _ ha => by rw [hw'_zero a ha, zero_smul])
      rcases ih T.card hT_lt (fun b => w' (eT b).val) (fun b => v (eT b).val)
        (fun b => (Finset.mem_filter.mp (eT b).property).2) hsum_T
        (fun b => hmem (eT b).val) (fun b => hL (eT b).val) with
        ⟨N, w'', f', hNK, hw''_pos, hw''_sum, hcomb⟩
      exact ⟨N, w'', fun b => (eT (f' b)).val, hNK, hw''_pos, hw''_sum, hcomb.trans hvec_T⟩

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
  classical
  -- Handle d = 0 separately so 1 ≠ 0 in M_d(ℂ) afterwards
  by_cases hd : d = 0
  · subst hd
    have hcr : choiRank Φ = 0 := by
      rcases hmu with ⟨N, hdecomp⟩
      rw [choiRank_eq_finrank_krausSubspace hdecomp]
      exact Module.finrank_zero_of_subsingleton
    have hos : operatorSystemDim Φ = 0 := by
      exact Module.finrank_zero_of_subsingleton
    refine ⟨by omega, by omega, 1, by omega, fun _ => 1, fun _ => 1,
      fun _ => by norm_num, by simp, fun _ => isUnitary_one, fun X => ?_⟩
    exact Subsingleton.elim _ _
  have h1_ne : (1 : Matrix (Fin d) (Fin d) ℂ) ≠ 0 := by
    intro h0
    have := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M ⟨0, Nat.pos_of_ne_zero hd⟩
      ⟨0, Nat.pos_of_ne_zero hd⟩) h0
    simp at this
  -- Normalize Φ via left unitary multiplication so 1 ∈ krausSubspace Φ'
  rcases exists_normalized_decomp hmu with
    ⟨U₀, hU₀, h1_mem, hcr_eq, hos_eq, hdec_iff, M₀, w, U, hw_pos, hw_sum, hU, _, hΦ'⟩
  let Φ' := leftMulChannel U₀ Φ
  have hM₀_pos : 0 < M₀ := pos_length_of_hasMixedUnitaryDecomp ⟨w, U, hw_pos, hw_sum, hU, hΦ'⟩
  -- r ≤ s since 1 ∈ krausSubspace Φ' implies krausSubspace Φ' ≤ operatorSystem Φ'
  have hL_le_S : krausSubspace Φ' ≤ operatorSystem Φ' := by
    intro Y hY
    refine Submodule.subset_span ⟨1, h1_mem, Y, hY, by simp⟩
  have hr_le_s : choiRank Φ ≤ operatorSystemDim Φ := by
    rw [← hcr_eq, ← hos_eq, choiRank_eq_finrank_krausSubspace ⟨w, U, hw_pos, hw_sum, hU, hΦ'⟩]
    exact Submodule.finrank_mono hL_le_S
  -- Choose a ℂ-basis E : Fin r → krausSubspace Φ'
  let r := choiRank Φ'
  have hr_eq : Module.finrank ℂ (krausSubspace Φ') = r :=
    (choiRank_eq_finrank_krausSubspace ⟨w, U, hw_pos, hw_sum, hU, hΦ'⟩).symm
  let bL := Module.finBasisOfFinrankEq ℂ (krausSubspace Φ') hr_eq
  let E : Fin r → Matrix (Fin d) (Fin d) ℂ := fun i => (bL i).1
  have hE_span : Submodule.span ℂ (Set.range E) = krausSubspace Φ' := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (bL i).2
    · intro A hA
      have hrepr := bL.sum_repr ⟨A, hA⟩
      have hval := congrArg Subtype.val hrepr
      simp only [Submodule.coe_sum, SetLike.val_smul] at hval
      rw [← hval]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- s ≤ r² from surjectivity of opSysMap E : M_r(ℂ) → operatorSystem Φ'
  have hrange_E := range_opSysMap_eq_operatorSystem (Φ := Φ') hE_span
  have hs_le_r2 : operatorSystemDim Φ ≤ (choiRank Φ) ^ 2 := by
    rw [← hcr_eq, ← hos_eq, operatorSystemDim, ← hrange_E]
    have h1 := LinearMap.finrank_range_add_finrank_ker (opSysMap E)
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] at h1
    change Module.finrank ℂ (LinearMap.range (opSysMap E)) ≤ r ^ 2
    nlinarith
  refine ⟨hr_le_s, hs_le_r2, ?_⟩
  -- Coordinates c a ∈ ℂ^r of each unitary U a
  have hU_mem : ∀ a : Fin M₀, U a ∈ krausSubspace Φ' := by
    intro a
    rw [krausSubspace_eq_span_range hw_pos hΦ']
    exact Submodule.subset_span ⟨a, rfl⟩
  let c : Fin M₀ → Fin r → ℂ := fun a i => bL.repr ⟨U a, hU_mem a⟩ i
  have hU_repr : ∀ a : Fin M₀, ∑ i : Fin r, c a i • E i = U a := by
    intro a
    have h := congrArg Subtype.val (bL.sum_repr ⟨U a, hU_mem a⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at h
    exact h
  let atom : Fin M₀ → Matrix (Fin r) (Fin r) ℂ := fun a => Matrix.vecMulVec (c a) (star (c a))
  have hatom_herm : ∀ a : Fin M₀, atom a ∈ hermSubmodule r := by
    intro a
    show (atom a)ᴴ = atom a
    ext i j
    simp [atom, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hatom_op : ∀ a : Fin M₀, opSysMap E (atom a) = 1 := by
    intro a
    rw [opSysMap_vecMulVec, hU_repr a, (hU a).2]
  -- Real linear restriction of opSysMap E to hermSubmodule r
  let T_R : hermSubmodule r →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    (opSysMap E).restrictScalars ℝ |>.comp (hermSubmodule r).subtype
  have hrange_TR : LinearMap.range T_R = (hermSubmodule r).map ((opSysMap E).restrictScalars ℝ) := by
    ext Z; simp [T_R, Submodule.mem_map]
  have hfin_range_TR : Module.finrank ℝ (LinearMap.range T_R) = operatorSystemDim Φ' := by
    rw [hrange_TR, finrank_real_herm_image_eq_complex_range (opSysMap E) (opSysMap_conjTranspose E),
      hrange_E, operatorSystemDim]
  have hfin_ker_TR : Module.finrank ℝ (LinearMap.ker T_R) = r ^ 2 - operatorSystemDim Φ' := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T_R
    rw [hfin_range_TR, finrank_hermSubmodule r] at h1
    omega
  -- Embed ker T_R into M_r(ℂ) and add span_ℝ {atom 0}
  let a₀ : Fin M₀ := ⟨0, hM₀_pos⟩
  let K_sub : Submodule ℝ (Matrix (Fin r) (Fin r) ℂ) :=
    (LinearMap.ker T_R).map (hermSubmodule r).subtype ⊔ Submodule.span ℝ {atom a₀}
  have hfin_K : Module.finrank ℝ K_sub ≤ r ^ 2 - operatorSystemDim Φ' + 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      ((LinearMap.ker T_R).map (hermSubmodule r).subtype) (Submodule.span ℝ {atom a₀})
    have h1 : Module.finrank ℝ ((LinearMap.ker T_R).map (hermSubmodule r).subtype) =
        r ^ 2 - operatorSystemDim Φ' := by
      rw [← hfin_ker_TR]
      exact (Submodule.equivMapOfInjective (hermSubmodule r).subtype Subtype.val_injective
        (LinearMap.ker T_R)).symm.finrank_eq
    have h2 : Module.finrank ℝ (Submodule.span ℝ {atom a₀}) ≤ 1 := by
      have := finrank_span_le_card (R := ℝ) ({atom a₀} : Set _)
      simpa using this
    change Module.finrank ℝ (((LinearMap.ker T_R).map (hermSubmodule r).subtype ⊔
      Submodule.span ℝ {atom a₀}) : Submodule ℝ _) ≤ _
    omega
  have hatom_mem_K : ∀ a : Fin M₀, atom a ∈ K_sub := by
    intro a
    have hdiff_herm : atom a - atom a₀ ∈ hermSubmodule r :=
      Submodule.sub_mem _ (hatom_herm a) (hatom_herm a₀)
    have hdiff_ker : (⟨atom a - atom a₀, hdiff_herm⟩ : hermSubmodule r) ∈ LinearMap.ker T_R := by
      rw [LinearMap.mem_ker]
      change opSysMap E (atom a - atom a₀) = 0
      rw [map_sub, hatom_op a, hatom_op a₀, sub_self]
    have h1 : atom a - atom a₀ ∈ (LinearMap.ker T_R).map (hermSubmodule r).subtype :=
      ⟨⟨atom a - atom a₀, hdiff_herm⟩, hdiff_ker, rfl⟩
    have h2 : atom a₀ ∈ Submodule.span ℝ {atom a₀} := Submodule.subset_span (Set.mem_singleton _)
    have heq : atom a = (atom a - atom a₀) + atom a₀ := by abel
    rw [heq]
    exact Submodule.add_mem K_sub (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
  -- Apply Carathéodory on K_sub
  rcases caratheodory_subspace_const_map K_sub hfin_K
      ((opSysMap E).restrictScalars ℝ) (1 : Matrix (Fin d) (Fin d) ℂ) h1_ne
      w atom hw_pos hw_sum hatom_mem_K hatom_op with
    ⟨N, w', f, hN_le, hw'_pos, hw'_sum, hcomb⟩
  have hN_le' : N ≤ (choiRank Φ) ^ 2 - operatorSystemDim Φ + 1 := by
    simpa only [r, Φ', hcr_eq, hos_eq] using hN_le
  refine ⟨N, hN_le', (hdec_iff N).mp ?_⟩
  refine ⟨w', fun b => U (f b), hw'_pos, hw'_sum, fun b => hU (f b), ?_⟩
  intro X
  rw [hΦ' X]
  have hexpand : ∀ (K : ℕ) (wt : Fin K → ℝ) (idx : Fin K → Fin M₀),
      ∑ k : Fin K, (wt k : ℂ) • (U (idx k) * X * (U (idx k))ᴴ) =
        ∑ i : Fin r, ∑ j : Fin r,
          ((∑ k : Fin K, wt k • atom (idx k)) i j) • (E i * X * (E j)ᴴ) := by
    intro K wt idx
    calc ∑ k : Fin K, (wt k : ℂ) • (U (idx k) * X * (U (idx k))ᴴ)
        = ∑ k : Fin K, (wt k : ℂ) •
            ((∑ i : Fin r, c (idx k) i • E i) * X * (∑ j : Fin r, c (idx k) j • E j)ᴴ) := by
          refine Finset.sum_congr rfl fun k _ => by rw [hU_repr (idx k)]
      _ = ∑ k : Fin K, ∑ i : Fin r, ∑ j : Fin r,
            ((wt k : ℂ) * (c (idx k) i * star (c (idx k) j))) • (E i * X * (E j)ᴴ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
            Finset.mul_sum, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          congr 1
          ring
      _ = ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin K,
            ((wt k : ℂ) * (c (idx k) i * star (c (idx k) j))) • (E i * X * (E j)ᴴ) := by
          calc ∑ k, ∑ i, ∑ j, _ = ∑ i, ∑ k, ∑ j, _ := Finset.sum_comm
            _ = ∑ i, ∑ j, ∑ k, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin r, ∑ j : Fin r,
            ((∑ k : Fin K, wt k • atom (idx k)) i j) • (E i * X * (E j)ᴴ) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_smul]
          congr 1
          simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, atom,
            Matrix.vecMulVec_apply, Pi.star_apply]
  have h1 := hexpand M₀ w id
  have h2 := hexpand N w' f
  dsimp only [id] at h1
  rw [h1, h2, hcomb]

end MaximumMixedUnitaryRankChoiThree
