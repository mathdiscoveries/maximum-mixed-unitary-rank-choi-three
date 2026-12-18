/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Challenge
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses

Covers affirmative and negative tests for all 9 specification definitions in
`Challenge.lean`, plus explicit hypothesis-satisfiability witnesses for every
binder-bearing compared theorem (`mixed_unitary_rank_le_sq_sub_opSys_add_one`,
`choi_rank_three_opSys_dim_three`, `fenchel_bunt_path_connected`,
`torus_modulus_locus_covered_by_five`, `choi_rank_three_opSys_dim_four_le_five`,
`choi_rank_three_mixed_unitary_rank_le_five`).
-/

@[expose] public section

namespace MaximumMixedUnitaryRankChoiThree.Sanity

open scoped BigOperators Matrix
open MaximumMixedUnitaryRankChoiThree

/-! ### Part 1: Affirmative and Negative Tests for All 9 Specification Definitions -/

theorem isUnitary_pos : IsUnitary (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  simp [IsUnitary]

theorem isUnitary_neg : ¬ IsUnitary (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro h
  have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h.1
  simp at h0

theorem choiMatrix_pos :
    choiMatrix (id : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) (0, 0) (0, 0) = 1 := by
  simp [choiMatrix]

theorem choiMatrix_neg :
    choiMatrix (fun _ : Matrix (Fin 1) (Fin 1) ℂ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) (0, 0) (0, 0) ≠ 1 := by
  simp [choiMatrix]

private lemma choiMatrix_id1_eq_one :
    choiMatrix (id : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i; fin_cases j; fin_cases k; fin_cases l
  simp [choiMatrix]

theorem choiRank_pos :
    choiRank (id : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
  rw [choiRank, choiMatrix_id1_eq_one, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin]

theorem choiRank_neg :
    choiRank (fun _ : Matrix (Fin 1) (Fin 1) ℂ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) ≠ 1 := by
  have h0 : choiMatrix (fun _ : Matrix (Fin 1) (Fin 1) ℂ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) = 0 := by
    ext p q; simp [choiMatrix]
  rw [choiRank, h0, Matrix.rank_zero]
  norm_num

theorem hasMixedUnitaryDecomp_pos :
    HasMixedUnitaryDecomp (id : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) 1 := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => by norm_num, by simp, fun _ => isUnitary_pos, fun X => ?_⟩
  simp

theorem hasMixedUnitaryDecomp_neg :
    ¬ HasMixedUnitaryDecomp (id : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) 0 := by
  rintro ⟨_, _, _, hsum, _, _⟩
  simp at hsum

theorem isMixedUnitaryChannel_pos :
    IsMixedUnitaryChannel (id : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) :=
  ⟨1, hasMixedUnitaryDecomp_pos⟩

theorem isMixedUnitaryChannel_neg :
    ¬ IsMixedUnitaryChannel (fun _ : Matrix (Fin 1) (Fin 1) ℂ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  rintro ⟨N, w, U, _, hw_sum, hU, hEq⟩
  have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) (hEq 1)
  have hsum_eq : (∑ a : Fin N, (w a : ℂ) • (U a * (1 : Matrix (Fin 1) (Fin 1) ℂ) * (U a)ᴴ)) =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have hmul : ∀ a : Fin N, U a * (1 : Matrix (Fin 1) (Fin 1) ℂ) * (U a)ᴴ = 1 := fun a => by
      rw [Matrix.mul_one, (hU a).1]
    simp_rw [hmul, ← Finset.sum_smul]
    have hcw : (∑ a : Fin N, (w a : ℂ)) = 1 := by exact_mod_cast hw_sum
    rw [hcw, one_smul]
  rw [hsum_eq] at h1
  simp at h1

theorem isMixedUnitaryRank_pos :
    IsMixedUnitaryRank (id : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) 1 := by
  refine ⟨hasMixedUnitaryDecomp_pos, fun M hM => ?_⟩
  by_contra hlt
  have hM0 : M = 0 := by omega
  subst hM0
  exact hasMixedUnitaryDecomp_neg hM

theorem isMixedUnitaryRank_neg :
    ¬ IsMixedUnitaryRank (id : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) 0 := by
  intro h
  exact hasMixedUnitaryDecomp_neg h.1

theorem krausSubspace_pos :
    (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈
      krausSubspace (id : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) := by
  apply Submodule.subset_span
  refine ⟨fun _ => 1, ?_⟩
  ext ⟨i, j⟩
  fin_cases i; fin_cases j
  simp [choiMatrix_id1_eq_one]

theorem krausSubspace_neg :
    (1 : Matrix (Fin 1) (Fin 1) ℂ) ∉
      krausSubspace (fun _ : Matrix (Fin 1) (Fin 1) ℂ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  have hbot : krausSubspace (fun _ : Matrix (Fin 1) (Fin 1) ℂ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) = ⊥ := by
    rw [krausSubspace, Submodule.span_eq_bot]
    rintro A ⟨v, hv⟩
    have h0 : choiMatrix (fun _ : Matrix (Fin 1) (Fin 1) ℂ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) = 0 := by
      ext p q; simp [choiMatrix]
    ext i j
    have hij := congrFun hv (i, j)
    simpa [h0] using hij
  rw [hbot, Submodule.mem_bot]
  intro h1
  have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h1
  simp at this

theorem operatorSystem_pos :
    (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈
      operatorSystem (id : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) :=
  Submodule.subset_span ⟨1, krausSubspace_pos, 1, krausSubspace_pos, by simp⟩

theorem operatorSystem_neg :
    (1 : Matrix (Fin 1) (Fin 1) ℂ) ∉
      operatorSystem (fun _ : Matrix (Fin 1) (Fin 1) ℂ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  have hbot : krausSubspace (fun _ : Matrix (Fin 1) (Fin 1) ℂ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) = ⊥ := by
    rw [krausSubspace, Submodule.span_eq_bot]
    rintro A ⟨v, hv⟩
    have h0 : choiMatrix (fun _ : Matrix (Fin 1) (Fin 1) ℂ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) = 0 := by
      ext p q; simp [choiMatrix]
    ext i j
    have hij := congrFun hv (i, j)
    simpa [h0] using hij
  have hSbot : operatorSystem (fun _ : Matrix (Fin 1) (Fin 1) ℂ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) = ⊥ := by
    rw [operatorSystem, hbot, Submodule.span_eq_bot]
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    rw [Submodule.mem_bot] at hX hY
    simp [hX, hY]
  rw [hSbot, Submodule.mem_bot]
  intro h1
  have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h1
  simp at this

theorem operatorSystemDim_pos :
    operatorSystemDim (id : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
  have htop : operatorSystem (id : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) = ⊤ := by
    rw [eq_top_iff]
    intro A _
    have hA : A = (A 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hA]
    exact Submodule.smul_mem _ _ operatorSystem_pos
  rw [operatorSystemDim, htop, finrank_top, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self]

theorem operatorSystemDim_neg :
    operatorSystemDim (fun _ : Matrix (Fin 1) (Fin 1) ℂ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) ≠ 1 := by
  have hbot : operatorSystem (fun _ : Matrix (Fin 1) (Fin 1) ℂ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) = ⊥ := by
    have hk : krausSubspace (fun _ : Matrix (Fin 1) (Fin 1) ℂ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) = ⊥ := by
      rw [krausSubspace, Submodule.span_eq_bot]
      rintro A ⟨v, hv⟩
      have h0 : choiMatrix (fun _ : Matrix (Fin 1) (Fin 1) ℂ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) = 0 := by
        ext p q; simp [choiMatrix]
      ext i j; have hij := congrFun hv (i, j); simpa [h0] using hij
    rw [operatorSystem, hk, Submodule.span_eq_bot]
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    rw [Submodule.mem_bot] at hX hY; simp [hX, hY]
  rw [operatorSystemDim, hbot, finrank_bot]
  norm_num

/-! ### Part 2: Explicit Hypothesis-Satisfiability Witnesses for All Binder-Bearing Compared Theorems -/

private lemma conj_single_apply {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (i j k l : Fin d) :
    (U * Matrix.single j l (1 : ℂ) * Uᴴ) i k = U i j * star (U k l) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr; simp [hr.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro m _ hm
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun r _ => ?_) _
    simp [hm.symm]
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- Hypothesis-satisfiability witness for Theorem 1 (`mixed_unitary_rank_le_sq_sub_opSys_add_one`). -/
theorem mixed_unitary_rank_le_sq_sub_opSys_add_one_nonvacuous :
    ∃ (d : ℕ) (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
      (_ : IsMixedUnitaryChannel Φ), True :=
  ⟨1, id, isMixedUnitaryChannel_pos, trivial⟩

/-- Diagonal `3 × 3` unitary triple `(diag(1,1,1), diag(1,-1,1), diag(1,1,-1))` with `r = 3, s = 3`. -/
private def diagVec3 : Fin 3 → Fin 3 → ℂ
  | ⟨0, _⟩ => ![1, 1, 1]
  | ⟨1, _⟩ => ![1, -1, 1]
  | ⟨2, _⟩ => ![1, 1, -1]

private def diagU3 (a : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (diagVec3 a)

private noncomputable def diagChannel3 (X : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ∑ a : Fin 3, ((1 / 3 : ℝ) : ℂ) • (diagU3 a * X * (diagU3 a)ᴴ)

private lemma diagU3_isUnitary (a : Fin 3) : IsUnitary (diagU3 a) := by
  have hsq : ∀ i : Fin 3, diagVec3 a i * star (diagVec3 a i) = 1 := by
    intro i; fin_cases a <;> fin_cases i <;> simp [diagVec3]
  have hsq' : ∀ i : Fin 3, star (diagVec3 a i) * diagVec3 a i = 1 := by
    intro i; fin_cases a <;> fin_cases i <;> simp [diagVec3]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [diagU3, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, hsq]
  · ext i j
    simp only [diagU3, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, hsq']

private lemma diagChannel3_decomp : HasMixedUnitaryDecomp diagChannel3 3 :=
  ⟨fun _ => 1 / 3, diagU3, fun _ => by norm_num, by norm_num [Fin.sum_univ_three],
    diagU3_isUnitary, fun _ => rfl⟩

private lemma choiMatrix_diagChannel3_apply (i j k l : Fin 3) :
    choiMatrix diagChannel3 (i, j) (k, l) =
      if i = j ∧ k = l then
        ∑ a : Fin 3, ((1 / 3 : ℝ) : ℂ) * (diagVec3 a i * star (diagVec3 a k))
      else 0 := by
  simp only [choiMatrix, Matrix.of_apply, diagChannel3, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, conj_single_apply, diagU3, Matrix.diagonal_apply]
  by_cases h : i = j ∧ k = l
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hij : i = j
    · have hkl : k ≠ l := fun hkl => h ⟨hij, hkl⟩
      simp [hij, hkl]
    · simp [hij]

/-- Hypothesis-satisfiability witness for Theorem 2 (`choi_rank_three_opSys_dim_three`):
`d = 3` diagonal channel with `IsMixedUnitaryChannel`, `choiRank = 3`, `operatorSystemDim = 3`. -/
theorem choi_rank_three_opSys_dim_three_nonvacuous :
    ∃ (d : ℕ) (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
      (_ : IsMixedUnitaryChannel Φ) (_ : choiRank Φ = 3) (_ : operatorSystemDim Φ = 3), True := by
  refine ⟨3, diagChannel3, ⟨3, diagChannel3_decomp⟩, ?_, ?_, trivial⟩
  · -- Compute exact Choi matrix rank = 3 via the 3 standard diagonal basis vectors
    let e3 : Fin 3 → (Fin 3 × Fin 3 → ℂ) :=
      ![fun p => if p = (0, 0) then 1 else 0,
        fun p => if p = (1, 1) then 1 else 0,
        fun p => if p = (2, 2) then 1 else 0]
    let w3 : Fin 3 → (Fin 3 × Fin 3 → ℂ) :=
      ![fun p => if p = (0, 0) then 3 / 2 else if p = (1, 1) then -3 / 4 else if p = (2, 2) then -3 / 4 else 0,
        fun p => if p = (0, 0) then -3 / 4 else if p = (1, 1) then 3 / 2 else if p = (2, 2) then 3 / 4 else 0,
        fun p => if p = (0, 0) then -3 / 4 else if p = (1, 1) then 3 / 4 else if p = (2, 2) then 3 / 2 else 0]
    have hw3_eq : ∀ r : Fin 3, (choiMatrix diagChannel3).mulVec (w3 r) = e3 r := by
      intro r
      ext ⟨i, j⟩
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp_rw [choiMatrix_diagChannel3_apply]
      by_cases hij : i = j
      · subst hij
        fin_cases r <;> fin_cases i <;>
          (simp [w3, e3, diagVec3, Fin.sum_univ_three]; norm_num)
      · have hzero : (∑ x : Fin 3, ∑ y : Fin 3,
            (if i = j ∧ x = y then
              ∑ a : Fin 3, ((1 / 3 : ℝ) : ℂ) * (diagVec3 a i * star (diagVec3 a x))
            else 0) * w3 r (x, y)) = 0 := by
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          simp [hij]
        rw [hzero]
        have hne : ∀ k : Fin 3, (i, j) ≠ (k, k) := fun k h =>
          hij ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
        fin_cases r <;> simp [e3, hne 0, hne 1, hne 2]
    have hrange_eq : LinearMap.range (choiMatrix diagChannel3).mulVecLin =
        Submodule.span ℂ (Set.range e3) := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        have hzero : ∀ i j : Fin 3, i ≠ j → (choiMatrix diagChannel3).mulVec v (i, j) = 0 := by
          intro i j hij
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          rw [choiMatrix_diagChannel3_apply]
          simp [hij]
        have hrepr : (choiMatrix diagChannel3).mulVecLin v =
            ((choiMatrix diagChannel3).mulVec v (0, 0)) • e3 0 +
            ((choiMatrix diagChannel3).mulVec v (1, 1)) • e3 1 +
            ((choiMatrix diagChannel3).mulVec v (2, 2)) • e3 2 := by
          ext ⟨i, j⟩
          by_cases hij : i = j
          · subst hij; fin_cases i <;> simp [e3]
          · have hne : ∀ k : Fin 3, (i, j) ≠ (k, k) := fun k h =>
              hij ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
            simp [hzero i j hij, e3, hne 0, hne 1, hne 2]
        rw [hrepr]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨r, rfl⟩
        exact ⟨w3 r, hw3_eq r⟩
    have hli : LinearIndependent ℂ e3 := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      fin_cases k
      · have h := congrFun hg (0, 0); simpa [Fin.sum_univ_three, e3] using h
      · have h := congrFun hg (1, 1); simpa [Fin.sum_univ_three, e3] using h
      · have h := congrFun hg (2, 2); simpa [Fin.sum_univ_three, e3] using h
    rw [choiRank, Matrix.rank, hrange_eq, finrank_span_eq_card hli, Fintype.card_fin]
  · -- operatorSystem diagChannel3 = diagonal 3×3 matrices, finrank = 3
    let E3 : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
      ![Matrix.single 0 0 1, Matrix.single 1 1 1, Matrix.single 2 2 1]
    let w3 : Fin 3 → (Fin 3 × Fin 3 → ℂ) :=
      ![fun p => if p = (0, 0) then 3 / 2 else if p = (1, 1) then -3 / 4 else if p = (2, 2) then -3 / 4 else 0,
        fun p => if p = (0, 0) then -3 / 4 else if p = (1, 1) then 3 / 2 else if p = (2, 2) then 3 / 4 else 0,
        fun p => if p = (0, 0) then -3 / 4 else if p = (1, 1) then 3 / 4 else if p = (2, 2) then 3 / 2 else 0]
    have hE3_mem : ∀ k : Fin 3, E3 k ∈ krausSubspace diagChannel3 := by
      intro k
      apply Submodule.subset_span
      refine ⟨w3 k, ?_⟩
      ext ⟨i, j⟩
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp_rw [choiMatrix_diagChannel3_apply]
      by_cases hij : i = j
      · subst hij
        fin_cases k <;> fin_cases i <;>
          (simp [E3, w3, diagVec3, Fin.sum_univ_three, Matrix.single]; norm_num)
      · have hzero : (∑ x : Fin 3, ∑ y : Fin 3,
            (if i = j ∧ x = y then
              ∑ a : Fin 3, ((1 / 3 : ℝ) : ℂ) * (diagVec3 a i * star (diagVec3 a x))
            else 0) * w3 k (x, y)) = 0 := by
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          simp [hij]
        rw [hzero]
        have hne : ∀ m : Fin 3, ¬ (m = i ∧ m = j) := fun m ⟨h1, h2⟩ => hij (h1.symm.trans h2)
        fin_cases k <;> simp [E3, Matrix.single, hne 0, hne 1, hne 2]
    have hK_le : krausSubspace diagChannel3 ≤ Submodule.span ℂ (Set.range E3) := by
      rw [krausSubspace, Submodule.span_le]
      rintro A ⟨v, hv⟩
      have hdiagA : ∀ i j : Fin 3, i ≠ j → A i j = 0 := by
        intro i j hij
        have h1 := congrFun hv (i, j)
        rw [h1, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        rw [choiMatrix_diagChannel3_apply]
        simp [hij]
      have hA : A = A 0 0 • E3 0 + A 1 1 • E3 1 + A 2 2 • E3 2 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [E3, Matrix.single, hdiagA]
      rw [hA]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    have hE3_conj : ∀ k : Fin 3, (E3 k)ᴴ = E3 k := by
      intro k
      have hEk : E3 k = Matrix.single k k (1 : ℂ) := by fin_cases k <;> rfl
      rw [hEk]; ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply]
      by_cases hi : k = i <;> by_cases hj : k = j <;> simp [hi, hj]
    have hE3_mul : ∀ k l : Fin 3, E3 k * E3 l = if k = l then E3 k else 0 := by
      intro k l
      have hEk : E3 k = Matrix.single k k (1 : ℂ) := by fin_cases k <;> rfl
      have hEl : E3 l = Matrix.single l l (1 : ℂ) := by fin_cases l <;> rfl
      rw [hEk, hEl]; ext i j
      simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single k]
      · by_cases hkl : k = l
        · subst hkl; by_cases hi : k = i <;> by_cases hj : k = j <;> simp [hi, hj]
        · simp [hkl, Ne.symm hkl]
      · intro r _ hr
        have : ¬ (k = i ∧ k = r) := fun h => hr h.2.symm
        simp [this]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hS_eq : operatorSystem diagChannel3 = Submodule.span ℂ (Set.range E3) := by
      apply le_antisymm
      · rw [operatorSystem, Submodule.span_le]
        rintro _ ⟨X, hX, Y, hY, rfl⟩
        have hX' := hK_le hX; have hY' := hK_le hY
        rw [Submodule.mem_span_range_iff_exists_fun] at hX' hY'
        rcases hX' with ⟨a, rfl⟩; rcases hY' with ⟨b, rfl⟩
        rw [Matrix.conjTranspose_sum, Finset.sum_mul]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [Finset.mul_sum]
        refine Submodule.sum_mem _ fun l _ => ?_
        rw [Matrix.conjTranspose_smul, hE3_conj, Matrix.smul_mul, Matrix.mul_smul, hE3_mul]
        by_cases hkl : k = l
        · subst hkl; simp only [↓reduceIte, smul_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
        · simp only [hkl, ↓reduceIte, smul_zero]
          exact Submodule.zero_mem _
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        have hEk : E3 k = (E3 k)ᴴ * E3 k := by
          rw [hE3_conj, hE3_mul]; simp
        exact Submodule.subset_span ⟨E3 k, hE3_mem k, E3 k, hE3_mem k, hEk⟩
    have hli : LinearIndependent ℂ E3 := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      fin_cases k
      · have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) hg
        simpa [Fin.sum_univ_three, E3, Matrix.single] using h
      · have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 1 1) hg
        simpa [Fin.sum_univ_three, E3, Matrix.single] using h
      · have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 2 2) hg
        simpa [Fin.sum_univ_three, E3, Matrix.single] using h
    rw [operatorSystemDim, hS_eq, finrank_span_eq_card hli, Fintype.card_fin]

/-- Hypothesis-satisfiability witness for Theorem 3 (`fenchel_bunt_path_connected`). -/
theorem fenchel_bunt_path_connected_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (A : Set (Fin n → ℝ)) (m : ℕ) (_ : m ≤ n)
      (S : Fin m → Set (Fin n → ℝ)) (_ : ∀ j, S j ⊆ A) (_ : ∀ j, IsPathConnected (S j))
      (_ : A ⊆ ⋃ j, S j) (M : ℕ) (w : Fin M → ℝ) (y : Fin M → Fin n → ℝ)
      (_ : ∀ i, 0 < w i) (_ : ∑ i, w i = 1) (_ : ∀ i, y i ∈ A), True :=
  ⟨1, by norm_num, {0}, 1, by norm_num, fun _ => {0}, fun _ => subset_rfl,
    fun _ => isPathConnected_singleton 0, fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩,
    1, fun _ => 1, fun _ => 0, fun _ => by norm_num, by simp,
    fun _ => Set.mem_singleton 0, trivial⟩

/-- Hypothesis-satisfiability witness for Theorem 4 (`torus_modulus_locus_covered_by_five`). -/
theorem torus_modulus_locus_covered_by_five_nonvacuous :
    ∃ (a b c : ℝ) (_ : 0 < a) (_ : 0 < b) (_ : 0 ≤ c), True :=
  ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, trivial⟩

/-- `2 × 2` Pauli channel `(1/3)(I X I + X_p X X_p + Z_p X Z_p)` with `r = 3, s = 4`. -/
private def pauliU3 : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => !![0, 1; 1, 0]
  | ⟨2, _⟩ => !![1, 0; 0, -1]

private noncomputable def pauliChannel2 (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : Fin 3, ((1 / 3 : ℝ) : ℂ) • (pauliU3 a * X * (pauliU3 a)ᴴ)

private lemma pauliU3_symm (a : Fin 3) : pauliU3 a 0 1 = pauliU3 a 1 0 := by
  fin_cases a <;> simp [pauliU3]

private lemma pauliU3_isUnitary (a : Fin 3) : IsUnitary (pauliU3 a) := by
  fin_cases a <;>
    exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliU3, Matrix.mul_apply, Matrix.conjTranspose_apply],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliU3, Matrix.mul_apply, Matrix.conjTranspose_apply]⟩

private lemma pauliChannel2_decomp : HasMixedUnitaryDecomp pauliChannel2 3 :=
  ⟨fun _ => 1 / 3, pauliU3, fun _ => by norm_num, by norm_num [Fin.sum_univ_three],
    pauliU3_isUnitary, fun _ => rfl⟩

private lemma choiMatrix_pauliChannel2_apply (i j k l : Fin 2) :
    choiMatrix pauliChannel2 (i, j) (k, l) =
      ∑ a : Fin 3, ((1 / 3 : ℝ) : ℂ) * (pauliU3 a i j * star (pauliU3 a k l)) := by
  simp only [choiMatrix, Matrix.of_apply, pauliChannel2, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, conj_single_apply]

/-- Hypothesis-satisfiability witness for Theorem 5 (`choi_rank_three_opSys_dim_four_le_five`):
`d = 2` Pauli channel with `choiRank = 3` and `operatorSystemDim = 4`. -/
theorem choi_rank_three_opSys_dim_four_le_five_nonvacuous :
    ∃ (d : ℕ) (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
      (_ : IsMixedUnitaryChannel Φ) (_ : choiRank Φ = 3) (_ : operatorSystemDim Φ = 4), True := by
  refine ⟨2, pauliChannel2, ⟨3, pauliChannel2_decomp⟩, ?_, ?_, trivial⟩
  · -- Column space of choiMatrix pauliChannel2 = span {vec I, vec X_p, vec Z_p}, dim = 3
    let vP : Fin 3 → (Fin 2 × Fin 2 → ℂ) := fun a p => pauliU3 a p.1 p.2
    have hmul_vP : ∀ a : Fin 3,
        (choiMatrix pauliChannel2).mulVec ((3 / 2 : ℂ) • vP a) = vP a := by
      intro a
      ext ⟨i, j⟩
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp_rw [choiMatrix_pauliChannel2_apply]
      fin_cases a <;> fin_cases i <;> fin_cases j <;>
        (simp [vP, pauliU3, Fin.sum_univ_two, Fin.sum_univ_three]; try norm_num)
    have hrange_eq : LinearMap.range (choiMatrix pauliChannel2).mulVecLin =
        Submodule.span ℂ (Set.range vP) := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        have hsym : (choiMatrix pauliChannel2).mulVecLin v (0, 1) =
            (choiMatrix pauliChannel2).mulVecLin v (1, 0) := by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
            choiMatrix_pauliChannel2_apply, pauliU3_symm]
        let y := (choiMatrix pauliChannel2).mulVecLin v
        have hrepr : y = ((y (0, 0) + y (1, 1)) / 2) • vP 0 + (y (0, 1)) • vP 1 +
            ((y (0, 0) - y (1, 1)) / 2) • vP 2 := by
          ext ⟨i, j⟩
          fin_cases i <;> fin_cases j
          · change y (0, 0) = _; simp [vP, pauliU3]; ring
          · change y (0, 1) = _; simp [vP, pauliU3]
          · change y (1, 0) = _; rw [show y (1, 0) = y (0, 1) from hsym.symm]; simp [vP, pauliU3]
          · change y (1, 1) = _; simp [vP, pauliU3]; ring
        rw [show (choiMatrix pauliChannel2).mulVecLin v = y from rfl, hrepr]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact ⟨(3 / 2 : ℂ) • vP a, hmul_vP a⟩
    have hli : LinearIndependent ℂ vP := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h00 := congrFun hg (0, 0)
      have h01 := congrFun hg (0, 1)
      have h11 := congrFun hg (1, 1)
      simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        vP, pauliU3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.zero_apply] at h00 h01 h11
      intro k; fin_cases k
      · change g 0 = 0; linear_combination (h00 + h11) / 2
      · change g 1 = 0; linear_combination h01
      · change g 2 = 0; linear_combination (h00 - h11) / 2
    rw [choiRank, Matrix.rank, hrange_eq, finrank_span_eq_card hli, Fintype.card_fin]
  · -- operatorSystem pauliChannel2 = ⊤ (all of M_2(ℂ)), finrank = 4
    let vP : Fin 3 → (Fin 2 × Fin 2 → ℂ) := fun a p => pauliU3 a p.1 p.2
    have hmem : ∀ a : Fin 3, pauliU3 a ∈ krausSubspace pauliChannel2 := by
      intro a
      apply Submodule.subset_span
      refine ⟨(3 / 2 : ℂ) • vP a, ?_⟩
      ext ⟨i, j⟩
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp_rw [choiMatrix_pauliChannel2_apply]
      fin_cases a <;> fin_cases i <;> fin_cases j <;>
        (simp [vP, pauliU3, Fin.sum_univ_two, Fin.sum_univ_three]; try norm_num)
    have hS0 : pauliU3 0 ∈ operatorSystem pauliChannel2 :=
      Submodule.subset_span ⟨pauliU3 0, hmem 0, pauliU3 0, hmem 0, by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauliU3, Matrix.mul_apply, Matrix.conjTranspose_apply]⟩
    have hS1 : pauliU3 1 ∈ operatorSystem pauliChannel2 :=
      Submodule.subset_span ⟨pauliU3 0, hmem 0, pauliU3 1, hmem 1, by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauliU3, Matrix.mul_apply, Matrix.conjTranspose_apply]⟩
    have hS2 : pauliU3 2 ∈ operatorSystem pauliChannel2 :=
      Submodule.subset_span ⟨pauliU3 0, hmem 0, pauliU3 2, hmem 2, by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauliU3, Matrix.mul_apply, Matrix.conjTranspose_apply]⟩
    have hS3 : (pauliU3 1)ᴴ * pauliU3 2 ∈ operatorSystem pauliChannel2 :=
      Submodule.subset_span ⟨pauliU3 1, hmem 1, pauliU3 2, hmem 2, rfl⟩
    have htop : operatorSystem pauliChannel2 = ⊤ := by
      rw [eq_top_iff]
      intro A _
      have hA : A = ((A 0 0 + A 1 1) / 2) • pauliU3 0 + ((A 0 1 + A 1 0) / 2) • pauliU3 1 +
          ((A 0 0 - A 1 1) / 2) • pauliU3 2 + ((A 1 0 - A 0 1) / 2) • ((pauliU3 1)ᴴ * pauliU3 2) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp [pauliU3, Matrix.mul_apply, Matrix.conjTranspose_apply]; ring)
      rw [hA]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ hS0) (Submodule.smul_mem _ _ hS1))
        (Submodule.smul_mem _ _ hS2)) (Submodule.smul_mem _ _ hS3)
    rw [operatorSystemDim, htop, finrank_top, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self]

/-- Hypothesis-satisfiability witness for Theorem 6 (`choi_rank_three_mixed_unitary_rank_le_five`). -/
theorem choi_rank_three_mixed_unitary_rank_le_five_nonvacuous :
    ∃ (d : ℕ) (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
      (_ : IsMixedUnitaryChannel Φ) (_ : choiRank Φ = 3), True :=
  let ⟨d, Φ, hmu, hr, _, _⟩ := choi_rank_three_opSys_dim_four_le_five_nonvacuous
  ⟨d, Φ, hmu, hr, trivial⟩

end MaximumMixedUnitaryRankChoiThree.Sanity
