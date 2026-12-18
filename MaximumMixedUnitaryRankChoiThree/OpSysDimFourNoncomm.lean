/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import MaximumMixedUnitaryRankChoiThree.ChannelBasics

/-!
# Critical Operator-System Dimension `s = 4`: Noncommuting Projection Case (`N = 3`)

When a normalized Choi-rank-3 mixed-unitary channel has `operatorSystemDim Φ = 4` and its
3-dimensional Kraus subspace `L = span_ℂ {1, P, Q}` is spanned by `1` together with two
noncommuting orthogonal projections `P, Q`, proves `PQ + QP = P + Q + a • 1` (`a ∈ ℝ`),
constructs the self-adjoint involutions `A = 2P - 1`, `B = 2Q - 1` with `AB + BA = c • 1`
(`|c| < 2`), reduces every unitary in `L` up to global phase to real coordinates in
`{1, iA, iB}`, and applies the real `3 × 3` symmetric spectral theorem to obtain
`HasMixedUnitaryDecomp Φ M` with `M ≤ 3` (hence `IsMixedUnitaryRank Φ 3`).
-/

@[expose] public section

namespace MaximumMixedUnitaryRankChoiThree

open scoped BigOperators Matrix
open Finset

/-! ### Step 1: Algebraic structure of noncommuting projections in a 4D operator system -/

private lemma offdiag_ne_zero_of_not_comm {d : ℕ}
    {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hPh : Pᴴ = P) (_hPp : P * P = P)
    (hQh : Qᴴ = Q) (hnc : P * Q ≠ Q * P) :
    P * Q * (1 - P) ≠ 0 ∧ (1 - P) * Q * P ≠ 0 := by
  have h1 : P * Q * (1 - P) ≠ 0 := by
    intro h0
    have hPQP : P * Q = P * Q * P := by
      have : P * Q - P * Q * P = 0 := by
        simpa [Matrix.mul_sub, Matrix.mul_one] using h0
      exact sub_eq_zero.mp this
    have hcomm : P * Q = Q * P := by
      have hadj := congrArg Matrix.conjTranspose hPQP
      simp only [Matrix.conjTranspose_mul, hPh, hQh, Matrix.mul_assoc] at hadj
      calc P * Q = P * Q * P := hPQP
        _ = P * (Q * P) := Matrix.mul_assoc P Q P
        _ = Q * P := hadj.symm
    exact hnc hcomm
  have h2 : (1 - P) * Q * P ≠ 0 := by
    intro h0
    have hadj := congrArg Matrix.conjTranspose h0
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero, hPh, hQh, Matrix.mul_assoc] at hadj
    rw [← Matrix.mul_assoc] at hadj
    exact h1 hadj
  exact ⟨h1, h2⟩

private lemma mul_not_mem_span_proj {d : ℕ}
    {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hPh : Pᴴ = P) (hPp : P * P = P)
    (hQh : Qᴴ = Q) (hnc : P * Q ≠ Q * P) :
    P * Q ∉ Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), P, Q} : Set _) := by
  rcases offdiag_ne_zero_of_not_comm hPh hPp hQh hnc with ⟨hR, hR'⟩
  intro hmem
  have hrange : ({(1 : Matrix (Fin d) (Fin d) ℂ), P, Q} : Set _) =
      Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), P, Q ] := by
    ext x
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨y, rfl⟩; fin_cases y <;> simp
  rw [hrange, Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, hc⟩
  have hEq : c 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + c 1 • P + c 2 • Q = P * Q := by
    simpa [Fin.sum_univ_three] using hc
  -- Multiply on left by (1 - P) and right by P
  have hlow : c 2 • ((1 - P) * Q * P) = 0 := by
    have hmul := congrArg (fun M => (1 - P) * M * P) hEq
    have h1P : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPp, sub_self]
    have hlhs : (1 - P) * (c 0 • 1 + c 1 • P + c 2 • Q) * P = c 2 • ((1 - P) * Q * P) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc]
      have hA : (1 - P) * P = 0 := h1P
      have hB : (1 - P) * (P * P) = 0 := by rw [hPp, h1P]
      rw [hA, hB, smul_zero, smul_zero, zero_add, zero_add]
    have hrhs : (1 - P) * (P * Q) * P = 0 := by
      rw [← Matrix.mul_assoc (1 - P) P Q, h1P, Matrix.zero_mul, Matrix.zero_mul]
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hc2_zero : c 2 = 0 := (smul_eq_zero.mp hlow).resolve_right hR'
  -- Multiply on left by P and right by (1 - P)
  have hup : P * Q * (1 - P) = c 2 • (P * Q * (1 - P)) := by
    have hmul := congrArg (fun M => P * M * (1 - P)) hEq
    have hP1 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPp, sub_self]
    have hlhs : P * (c 0 • 1 + c 1 • P + c 2 • Q) * (1 - P) = c 2 • (P * Q * (1 - P)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc]
      rw [hP1, Matrix.mul_zero, smul_zero, smul_zero, zero_add, zero_add]
    have hrhs : P * (P * Q) * (1 - P) = P * Q * (1 - P) := by
      rw [← Matrix.mul_assoc P P Q, hPp]
    rw [hlhs, hrhs] at hmul
    exact hmul.symm
  rw [hc2_zero, zero_smul] at hup
  exact hR hup

/-- Under `dim_ℂ S = 4`, noncommuting orthogonal projections `P, Q` with `L = span(1, P, Q)`
satisfy `P * Q + Q * P = P + Q + a • 1` for a real scalar `a` and `{1, P, Q, P * Q}` is
linearly independent. -/
private lemma proj_anticomm_relation {d : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hPh : Pᴴ = P) (hPp : P * P = P)
    (hQh : Qᴴ = Q) (hQp : Q * Q = Q)
    (hnc : P * Q ≠ Q * P)
    (hliL : LinearIndependent ℂ ![ (1 : Matrix (Fin d) (Fin d) ℂ), P, Q ])
    (hspanL : Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), P, Q} : Set _) = krausSubspace Φ)
    (hs : operatorSystemDim Φ = 4) :
    LinearIndependent ℂ ![ (1 : Matrix (Fin d) (Fin d) ℂ), P, Q, P * Q ] ∧
    ∃ a : ℝ, P * Q + Q * P = P + Q + (a : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rcases offdiag_ne_zero_of_not_comm hPh hPp hQh hnc with ⟨hR, hR'⟩
  have hPQ_not : P * Q ∉ Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), P, Q} : Set _) :=
    mul_not_mem_span_proj hPh hPp hQh hnc
  have hli4 : LinearIndependent ℂ ![ (1 : Matrix (Fin d) (Fin d) ℂ), P, Q, P * Q ] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + g 1 • P + g 2 • Q + g 3 • (P * Q) = 0 := by
      simpa [Fin.sum_univ_four] using hg
    have hg3 : g 3 = 0 := by
      by_contra h3
      have hmem : P * Q ∈ Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), P, Q} : Set _) := by
        have heq : P * Q = (-(g 0 / g 3)) • (1 : Matrix (Fin d) (Fin d) ℂ) +
            (-(g 1 / g 3)) • P + (-(g 2 / g 3)) • Q := by
          ext i j
          have := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hg'
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
          field_simp [h3]
          linear_combination this
        rw [heq]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      exact hPQ_not hmem
    rw [hg3, zero_smul, add_zero] at hg'
    have h012 : ∀ i : Fin 3, ![g 0, g 1, g 2] i = 0 :=
      Fintype.linearIndependent_iff.mp hliL ![g 0, g 1, g 2] (by simpa [Fin.sum_univ_three] using hg')
    intro i
    fin_cases i
    · exact h012 0
    · exact h012 1
    · exact h012 2
    · exact hg3
  refine ⟨hli4, ?_⟩
  -- Show span {1, P, Q, P * Q} = operatorSystem Φ
  have h1L : (1 : Matrix (Fin d) (Fin d) ℂ) ∈ krausSubspace Φ :=
    hspanL ▸ Submodule.subset_span (by simp)
  have hPL : P ∈ krausSubspace Φ := hspanL ▸ Submodule.subset_span (by simp)
  have hQL : Q ∈ krausSubspace Φ := hspanL ▸ Submodule.subset_span (by simp)
  have hleS : Submodule.span ℂ (Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), P, Q, P * Q ]) ≤
      operatorSystem Φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨1, h1L, 1, h1L, by simp⟩
    · exact Submodule.subset_span ⟨1, h1L, P, hPL, by simp⟩
    · exact Submodule.subset_span ⟨1, h1L, Q, hQL, by simp⟩
    · exact Submodule.subset_span ⟨P, hPL, Q, hQL, by simp [hPh]⟩
  have hfin4 : Module.finrank ℂ
      (Submodule.span ℂ (Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), P, Q, P * Q ])) = 4 := by
    rw [finrank_span_eq_card hli4, Fintype.card_fin]
  have heqS : Submodule.span ℂ (Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), P, Q, P * Q ]) =
      operatorSystem Φ :=
    Submodule.eq_of_le_of_finrank_le hleS (by rw [hfin4]; exact le_of_eq hs)
  -- Expand Q * P ∈ operatorSystem Φ in {1, P, Q, P * Q}
  have hQP_mem : Q * P ∈ Submodule.span ℂ
      (Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), P, Q, P * Q ]) := by
    rw [heqS]
    exact Submodule.subset_span ⟨Q, hQL, P, hPL, by rw [hQh]⟩
  rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp hQP_mem with ⟨c, hc⟩
  have hQP : c 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + c 1 • P + c 2 • Q + c 3 • (P * Q) = Q * P := by
    simpa [Fin.sum_univ_four] using hc
  -- Multiply on left by (1 - P) and right by P -> c 2 = 1
  have h1P : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPp, sub_self]
  have hP1 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPp, sub_self]
  have hc2 : c 2 = 1 := by
    have hmul := congrArg (fun M => (1 - P) * M * P) hQP
    have hlhs : (1 - P) * (c 0 • 1 + c 1 • P + c 2 • Q + c 3 • (P * Q)) * P =
        c 2 • ((1 - P) * Q * P) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc]
      have hB : (1 - P) * (P * P) = 0 := by rw [hPp, h1P]
      have hD : (1 - P) * (P * (Q * P)) = 0 := by
        rw [← Matrix.mul_assoc (1 - P) P, h1P, Matrix.zero_mul]
      rw [h1P, hB, hD, smul_zero, smul_zero, smul_zero, zero_add, zero_add, add_zero]
    have hrhs : (1 - P) * (Q * P) * P = (1 - P) * Q * P := by
      simp only [Matrix.mul_assoc, hPp]
    rw [hlhs, hrhs] at hmul
    have hdiff : (c 2 - 1) • ((1 - P) * Q * P) = 0 := by
      rw [sub_smul, one_smul, hmul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hR')
  -- Multiply on left by P and right by (1 - P) -> c 2 + c 3 = 0 -> c 3 = -1
  have hc3 : c 3 = -1 := by
    have hmul := congrArg (fun M => P * M * (1 - P)) hQP
    have hlhs : P * (c 0 • 1 + c 1 • P + c 2 • Q + c 3 • (P * Q)) * (1 - P) =
        (c 2 + c 3) • (P * Q * (1 - P)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc]
      have hD : P * (P * (Q * (1 - P))) = P * (Q * (1 - P)) := by
        rw [← Matrix.mul_assoc P P, hPp]
      rw [hP1, Matrix.mul_zero, hD, smul_zero, smul_zero, zero_add, zero_add, ← add_smul]
    have hrhs : P * (Q * P) * (1 - P) = 0 := by
      simp only [Matrix.mul_assoc, hP1, Matrix.mul_zero]
    rw [hlhs, hrhs] at hmul
    have hsum0 : c 2 + c 3 = 0 := (smul_eq_zero.mp hmul).resolve_right hR
    rw [hc2] at hsum0
    linear_combination hsum0
  -- So P * Q + Q * P = c 0 • 1 + c 1 • P + Q
  have hsum_eq : P * Q + Q * P = c 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + c 1 • P + Q := by
    rw [hc2, hc3] at hQP
    ext i j
    have := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hQP
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul, neg_mul] at this ⊢
    linear_combination -this
  -- Multiply on left by Q and right by (1 - Q) -> c 1 = 1
  rcases offdiag_ne_zero_of_not_comm hQh hQp hPh hnc.symm with ⟨hRQ, _⟩
  have hQ1 : Q * (1 - Q) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hQp, sub_self]
  have hc1 : c 1 = 1 := by
    have hmul := congrArg (fun M => Q * M * (1 - Q)) hsum_eq
    have hlhs : Q * (P * Q + Q * P) * (1 - Q) = Q * P * (1 - Q) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hQ1, Matrix.mul_zero,
        zero_add]
      rw [← Matrix.mul_assoc Q Q, hQp]
    have hrhs : Q * (c 0 • 1 + c 1 • P + Q) * (1 - Q) = c 1 • (Q * P * (1 - Q)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc]
      rw [hQ1, Matrix.mul_zero, smul_zero, zero_add, add_zero]
    rw [hlhs, hrhs] at hmul
    have hdiff : (c 1 - 1) • (Q * P * (1 - Q)) = 0 := by
      rw [sub_smul, one_smul, ← hmul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hRQ)
  -- Take adjoints to see c 0 ∈ ℝ
  have hsum_eq' : P * Q + Q * P = P + Q + c 0 • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [hc1, one_smul] at hsum_eq
    rw [hsum_eq]; abel
  have hreal_c0 : star (c 0) = c 0 := by
    have hadj := congrArg Matrix.conjTranspose hsum_eq'
    have hLHS_h : (P * Q + Q * P)ᴴ = P * Q + Q * P := by
      simp [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hPh, hQh, add_comm]
    rw [hLHS_h] at hadj
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hPh, hQh] at hadj
    have hdiff : (c 0 - star (c 0)) • (1 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
      ext i j
      have e1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hsum_eq'
      have e2 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hadj
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at e1 e2 ⊢
      linear_combination e2 - e1
    have h1ne : (1 : Matrix (Fin d) (Fin d) ℂ) ≠ 0 := by
      intro h0
      have := congrArg (fun M => M * Q) h0
      simp only [Matrix.one_mul, Matrix.zero_mul] at this
      exact hnc (by rw [this, Matrix.mul_zero, Matrix.zero_mul])
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right h1ne)).symm
  refine ⟨(c 0).re, ?_⟩
  have hc0_eq : ((c 0).re : ℂ) = c 0 := by
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im hreal_c0
      simp only [Complex.star_def, Complex.conj_im] at him
      simp; linarith
  rw [hc0_eq]
  exact hsum_eq'

/-! ### Step 2: Involutions `A = 2P - 1`, `B = 2Q - 1` and real coordinates in `{1, iA, iB}` -/

/-- Main theorem for the `s = 4` noncommuting case: if `Φ` is a normalized mixed-unitary channel
whose Kraus subspace `L = span_ℂ {1, P, Q}` is spanned by `1` and two noncommuting orthogonal
projections `P, Q`, and `operatorSystemDim Φ = 4`, then `Φ` admits a mixed-unitary decomposition
of length `M ≤ 3`. -/
theorem opSys_dim_four_noncomm_le_three {d : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hmu : IsMixedUnitaryChannel Φ)
    (hPh : Pᴴ = P) (hPp : P * P = P)
    (hQh : Qᴴ = Q) (hQp : Q * Q = Q)
    (hnc : P * Q ≠ Q * P)
    (hliL : LinearIndependent ℂ ![ (1 : Matrix (Fin d) (Fin d) ℂ), P, Q ])
    (hspanL : Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), P, Q} : Set _) = krausSubspace Φ)
    (hs : operatorSystemDim Φ = 4) :
    ∃ M : ℕ, M ≤ 3 ∧ HasMixedUnitaryDecomp Φ M := by
  classical
  rcases proj_anticomm_relation hPh hPp hQh hQp hnc hliL hspanL hs with ⟨hli4, a, hPQ_sum⟩
  let A : Matrix (Fin d) (Fin d) ℂ := (2 : ℂ) • P - 1
  let B : Matrix (Fin d) (Fin d) ℂ := (2 : ℂ) • Q - 1
  let c : ℝ := 4 * a + 2
  have hAh : Aᴴ = A := by
    simp [A, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hPh]
  have hBh : Bᴴ = B := by
    simp [B, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hQh]
  have hA2 : A * A = 1 := by
    dsimp [A]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, hPp, smul_smul]
    ext i j; simp; ring
  have hB2 : B * B = 1 := by
    dsimp [B]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, hQp, smul_smul]
    ext i j; simp; ring
  have hAB_sum : A * B + B * A = (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    dsimp [A, B, c]
    have hmul1 : ((2 : ℂ) • P - 1) * ((2 : ℂ) • Q - 1) =
        (4 : ℂ) • (P * Q) - (2 : ℂ) • P - (2 : ℂ) • Q + 1 := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.one_mul, smul_smul]
      ext i j; simp; ring
    have hmul2 : ((2 : ℂ) • Q - 1) * ((2 : ℂ) • P - 1) =
        (4 : ℂ) • (Q * P) - (2 : ℂ) • Q - (2 : ℂ) • P + 1 := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.one_mul, smul_smul]
      ext i j; simp; ring
    rw [hmul1, hmul2]
    ext i j
    have h0 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hPQ_sum
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] at h0 ⊢
    linear_combination 4 * h0
  -- Linear independence of {1, A, B, A * B}
  have hliAB : LinearIndependent ℂ ![ (1 : Matrix (Fin d) (Fin d) ℂ), A, B, A * B ] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + g 1 • A + g 2 • B + g 3 • (A * B) = 0 := by
      simpa [Fin.sum_univ_four] using hg
    have hAB_exp : A * B = (4 : ℂ) • (P * Q) - (2 : ℂ) • P - (2 : ℂ) • Q + 1 := by
      dsimp [A, B]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.one_mul, smul_smul]
      ext i j; simp; ring
    have hcomb : (g 0 - g 1 - g 2 + g 3) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        (2 * g 1 - 2 * g 3) • P + (2 * g 2 - 2 * g 3) • Q + (4 * g 3) • (P * Q) = 0 := by
      have h1 : g 3 • (A * B) = g 3 • ((4 : ℂ) • (P * Q) - (2 : ℂ) • P - (2 : ℂ) • Q + 1) := by
        rw [hAB_exp]
      ext i j
      have h0 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hg'
      have h1' := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) h1
      simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at h0 h1' ⊢
      linear_combination h0 - h1'
    have hcoeffs := Fintype.linearIndependent_iff.mp hli4
      ![g 0 - g 1 - g 2 + g 3, 2 * g 1 - 2 * g 3, 2 * g 2 - 2 * g 3, 4 * g 3]
      (by simpa [Fin.sum_univ_four] using hcomb)
    have e0 : g 0 - g 1 - g 2 + g 3 = 0 := hcoeffs 0
    have e1 : 2 * g 1 - 2 * g 3 = 0 := hcoeffs 1
    have e2 : 2 * g 2 - 2 * g 3 = 0 := hcoeffs 2
    have e3 : 4 * g 3 = 0 := hcoeffs 3
    intro i
    fin_cases i
    · change g 0 = 0; linear_combination e0 + e1 / 2 + e2 / 2 + e3 / 4
    · change g 1 = 0; linear_combination e1 / 2 + e3 / 4
    · change g 2 = 0; linear_combination e2 / 2 + e3 / 4
    · change g 3 = 0; linear_combination e3 / 4
  -- Define basis E = ![1, iA, iB] of krausSubspace Φ
  let E : Fin 3 → Matrix (Fin d) (Fin d) ℂ := ![ (1 : Matrix (Fin d) (Fin d) ℂ), Complex.I • A, Complex.I • B ]
  have h1_ne : (1 : Matrix (Fin d) (Fin d) ℂ) ≠ 0 := by
    intro h0
    have := congrArg (fun M => M * Q) h0
    simp only [Matrix.one_mul, Matrix.zero_mul] at this
    exact hnc (by rw [this, Matrix.mul_zero, Matrix.zero_mul])
  -- Quadratic form α(r) = r₀² + r₁² + r₂² + c * r₁ * r₂ for real r : Fin 3 → ℝ
  have hY_mul : ∀ r : Fin 3 → ℝ,
      let Y := (r 0 : ℂ) • E 0 + (r 1 : ℂ) • E 1 + (r 2 : ℂ) • E 2
      Yᴴ * Y = (((r 0) ^ 2 + (r 1) ^ 2 + (r 2) ^ 2 + c * r 1 * r 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
    intro r
    dsimp only [E]
    have hY : (r 0 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (r 1 : ℂ) • (Complex.I • A) +
        (r 2 : ℂ) • (Complex.I • B) =
        (r 0 : ℂ) • 1 + ((r 1 : ℂ) * Complex.I) • A + ((r 2 : ℂ) * Complex.I) • B := by
      simp [smul_smul]
    have hYh : ((r 0 : ℂ) • 1 + ((r 1 : ℂ) * Complex.I) • A + ((r 2 : ℂ) * Complex.I) • B)ᴴ =
        (r 0 : ℂ) • 1 + (-((r 1 : ℂ) * Complex.I)) • A + (-((r 2 : ℂ) * Complex.I)) • B := by
      simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hAh, hBh]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [hY, hYh]
    -- Expand the product using A^2 = 1, B^2 = 1, AB + BA = c • 1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hA2, hB2]
    ext i j
    have hABij := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hAB_sum
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hABij
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_pow]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (r 1 : ℂ) * (r 2 : ℂ) * hABij -
      ((r 1 : ℂ) ^ 2 * (1 : Matrix (Fin d) (Fin d) ℂ) i j +
        (r 2 : ℂ) ^ 2 * (1 : Matrix (Fin d) (Fin d) ℂ) i j +
        (r 1 : ℂ) * (r 2 : ℂ) * (A * B) i j + (r 1 : ℂ) * (r 2 : ℂ) * (B * A) i j) * hI2
  -- Strict positivity of the quadratic form for every nonzero real vector r
  have hq_pos : ∀ r : Fin 3 → ℝ, r ≠ 0 →
      0 < (r 0) ^ 2 + (r 1) ^ 2 + (r 2) ^ 2 + c * r 1 * r 2 := by
    intro r hr_ne
    let Y := (r 0 : ℂ) • E 0 + (r 1 : ℂ) • E 1 + (r 2 : ℂ) • E 2
    have hY_ne : Y ≠ 0 := by
      intro hY0
      have hlin := Fintype.linearIndependent_iff.mp hliAB
        ![(r 0 : ℂ), (r 1 : ℂ) * Complex.I, (r 2 : ℂ) * Complex.I, 0]
      have hsum0 : ∑ k : Fin 4,
          (![(r 0 : ℂ), (r 1 : ℂ) * Complex.I, (r 2 : ℂ) * Complex.I, 0] k) •
            (![(1 : Matrix (Fin d) (Fin d) ℂ), A, B, A * B] k) = 0 := by
        simpa [Fin.sum_univ_four, Y, E, smul_smul] using hY0
      have hall := hlin hsum0
      apply hr_ne
      ext k
      fin_cases k
      · exact Complex.ofReal_eq_zero.mp (hall 0)
      · have h1 : (r 1 : ℂ) * Complex.I = 0 := hall 1
        exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right Complex.I_ne_zero)
      · have h2 : (r 2 : ℂ) * Complex.I = 0 := hall 2
        exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right Complex.I_ne_zero)
    have hex_entry : ∃ i j : Fin d, Y i j ≠ 0 := by
      by_contra hno; push Not at hno
      exact hY_ne (by ext i j; exact hno i j)
    rcases hex_entry with ⟨i₀, j₀, hij⟩
    have hdiag := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (M j₀ j₀).re) (hY_mul r)
    have hlhs : ((Yᴴ * Y) j₀ j₀).re = ∑ i : Fin d, Complex.normSq (Y i j₀) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_mul_self_eq_normSq, Complex.ofReal_re]
    have hpos_sum : 0 < ∑ i : Fin d, Complex.normSq (Y i j₀) := by
      refine Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
        ⟨i₀, Finset.mem_univ _, Complex.normSq_pos.mpr hij⟩
    have h1j : ((1 : Matrix (Fin d) (Fin d) ℂ) j₀ j₀) = 1 := by simp
    simp only [Matrix.smul_apply, smul_eq_mul, h1j, mul_one, Complex.ofReal_re] at hdiag
    linarith [hdiag, hlhs, hpos_sum]
  -- Every unitary X ∈ krausSubspace Φ equals ω • (∑ r_k E_k) for ‖ω‖ = 1 and real r
  have hexists_real_coord : ∀ X : Matrix (Fin d) (Fin d) ℂ,
      X ∈ krausSubspace Φ → IsUnitary X →
      ∃ (ω : ℂ) (r : Fin 3 → ℝ),
        ‖ω‖ = 1 ∧ X = ω • ((r 0 : ℂ) • E 0 + (r 1 : ℂ) • E 1 + (r 2 : ℂ) • E 2) := by
    intro X hX hXu
    -- Write X in span {1, A, B}
    have hspanAB : krausSubspace Φ = Submodule.span ℂ (Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), A, B ]) := by
      rw [← hspanL]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro M (hM | hM | hM)
        · rw [hM]; exact Submodule.subset_span ⟨0, rfl⟩
        · rw [hM]
          have hPeq : P = ((2 : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) + ((2 : ℂ)⁻¹) • A := by
            ext i j; simp [A]; ring
          rw [hPeq]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
        · rw [hM]
          have hQeq : Q = ((2 : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) + ((2 : ℂ)⁻¹) • B := by
            ext i j; simp [B]; ring
          rw [hQeq]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span (by simp)
        · exact Submodule.sub_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.subset_span (by simp))
        · exact Submodule.sub_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.subset_span (by simp))
    rw [hspanAB, Submodule.mem_span_range_iff_exists_fun] at hX
    rcases hX with ⟨u, hu⟩
    let x := u 0; let y := u 1; let z := u 2
    have hXeq : X = x • (1 : Matrix (Fin d) (Fin d) ℂ) + y • A + z • B := by
      simpa [Fin.sum_univ_three, x, y, z] using hu.symm
    -- Expand Xᴴ * X = 1 in the independent basis {1, A, B, A * B}
    have hX2 : Xᴴ * X =
        (star x * x + star y * y + star z * z + (c : ℂ) * star z * y) •
          (1 : Matrix (Fin d) (Fin d) ℂ) +
        (star x * y + star y * x) • A +
        (star x * z + star z * x) • B +
        (star y * z - star z * y) • (A * B) := by
      rw [hXeq]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        hAh, hBh, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hA2, hB2]
      ext i j
      have hABij := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hAB_sum
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hABij
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (star z * y) * hABij
    rw [hXu.2] at hX2
    have hrel0 : (star x * x + star y * y + star z * z + (c : ℂ) * star z * y - 1) •
          (1 : Matrix (Fin d) (Fin d) ℂ) +
        (star x * y + star y * x) • A +
        (star x * z + star z * x) • B +
        (star y * z - star z * y) • (A * B) = 0 := by
      ext i j
      have h0 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hX2
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0 ⊢
      linear_combination -h0
    have hcoeffs := Fintype.linearIndependent_iff.mp hliAB
      ![star x * x + star y * y + star z * z + (c : ℂ) * star z * y - 1,
        star x * y + star y * x,
        star x * z + star z * x,
        star y * z - star z * y]
      (by simpa [Fin.sum_univ_four] using hrel0)
    have hxy : star x * y + star y * x = 0 := hcoeffs 1
    have hxz : star x * z + star z * x = 0 := hcoeffs 2
    have hyz : star y * z - star z * y = 0 := hcoeffs 3
    -- Case split on x = 0 / y = 0 / z = 0
    by_cases hx0 : x ≠ 0
    · let ω : ℂ := x / (‖x‖ : ℂ)
      have hnx_pos : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx0
      have hnx_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnx_pos)
      have hω_norm : ‖ω‖ = 1 := by
        simp [ω, Complex.norm_real, div_self (ne_of_gt hnx_pos)]
      have hω_mul : ω * star ω = 1 := by
        rw [mul_star_self_eq_normSq, Complex.normSq_eq_norm_sq, hω_norm]; norm_num
      let y' := star ω * y
      let z' := star ω * z
      have hy'_re : y'.re = 0 := by
        have h1 : y' + star y' = 0 := by
          have hmul : (star x / (‖x‖ : ℂ)) * y + (x / (‖x‖ : ℂ)) * star y = 0 := by
            have := congrArg (fun t : ℂ => t / (‖x‖ : ℂ)) hxy
            linear_combination this
          simpa [y', ω, Complex.star_def, map_div₀, Complex.conj_ofReal, mul_comm] using hmul
        have := congrArg Complex.re h1
        simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at this
        linarith
      have hz'_re : z'.re = 0 := by
        have h1 : z' + star z' = 0 := by
          have hmul : (star x / (‖x‖ : ℂ)) * z + (x / (‖x‖ : ℂ)) * star z = 0 := by
            have := congrArg (fun t : ℂ => t / (‖x‖ : ℂ)) hxz
            linear_combination this
          simpa [z', ω, Complex.star_def, map_div₀, Complex.conj_ofReal, mul_comm] using hmul
        have := congrArg Complex.re h1
        simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at this
        linarith
      refine ⟨ω, ![‖x‖, y'.im, z'.im], hω_norm, ?_⟩
      have hx_eq : x = ω * (‖x‖ : ℂ) := by simp [ω, div_mul_cancel₀ _ hnx_ne]
      have hy_eq : y = ω * ((y'.im : ℂ) * Complex.I) := by
        have hy'eq : y' = (y'.im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [hy'_re]
        calc y = (ω * star ω) * y := by rw [hω_mul, one_mul]
          _ = ω * y' := by rw [mul_assoc]
          _ = ω * ((y'.im : ℂ) * Complex.I) := by congr 1
      have hz_eq : z = ω * ((z'.im : ℂ) * Complex.I) := by
        have hz'eq : z' = (z'.im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [hz'_re]
        calc z = (ω * star ω) * z := by rw [hω_mul, one_mul]
          _ = ω * z' := by rw [mul_assoc]
          _ = ω * ((z'.im : ℂ) * Complex.I) := by congr 1
      conv_lhs => rw [hXeq, hx_eq, hy_eq, hz_eq]
      ext i j
      simp only [E, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    · push Not at hx0
      by_cases hy0 : y ≠ 0
      · let ω : ℂ := -Complex.I * y / (‖y‖ : ℂ)
        have hny_pos : (0 : ℝ) < ‖y‖ := norm_pos_iff.mpr hy0
        have hny_ne : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hny_pos)
        have hω_norm : ‖ω‖ = 1 := by
          simp [ω, Complex.norm_real, div_self (ne_of_gt hny_pos)]
        have hω_mul : ω * star ω = 1 := by
          rw [mul_star_self_eq_normSq, Complex.normSq_eq_norm_sq, hω_norm]; norm_num
        let z' := star ω * z
        have hz'_re : z'.re = 0 := by
          have h1 : z' + star z' = 0 := by
            have hstar_ω : star ω = Complex.I * star y / (‖y‖ : ℂ) := by
              simp [ω, Complex.conj_I, Complex.conj_ofReal]
            have hmul : (Complex.I * star y / (‖y‖ : ℂ)) * z + (-Complex.I * y / (‖y‖ : ℂ)) * star z = 0 := by
              have := congrArg (fun t : ℂ => Complex.I * t / (‖y‖ : ℂ)) hyz
              have hEq0 : Complex.I * (star y * z - star z * y) / (‖y‖ : ℂ) = 0 := by simpa using this
              linear_combination hEq0
            have hstar_z' : star z' = ω * star z := by
              simp [z', star_mul', mul_comm]
            rw [hstar_z']
            simpa only [z', hstar_ω, ω] using hmul
          have := congrArg Complex.re h1
          simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at this
          linarith
        refine ⟨ω, ![0, ‖y‖, z'.im], hω_norm, ?_⟩
        have hy_eq : y = ω * ((‖y‖ : ℂ) * Complex.I) := by
          dsimp [ω]
          field_simp [hny_ne]
          ring_nf
          rw [Complex.I_sq]
          ring
        have hz_eq : z = ω * ((z'.im : ℂ) * Complex.I) := by
          have hz'eq : z' = (z'.im : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [hz'_re]
          calc z = (ω * star ω) * z := by rw [hω_mul, one_mul]
            _ = ω * z' := by rw [mul_assoc]
            _ = ω * ((z'.im : ℂ) * Complex.I) := by congr 1
        conv_lhs => rw [hXeq, hx0, zero_smul, zero_add, hy_eq, hz_eq]
        ext i j
        simp only [E, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Complex.ofReal_zero, zero_mul, zero_add]
        ring
      · push Not at hy0
        have hz0 : z ≠ 0 := by
          intro hz0
          rw [hx0, hy0, hz0, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hXeq
          have h0 := hXu.2
          rw [hXeq, Matrix.conjTranspose_zero, Matrix.zero_mul] at h0
          exact h1_ne h0.symm
        let ω : ℂ := -Complex.I * z / (‖z‖ : ℂ)
        have hnz_pos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
        have hnz_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnz_pos)
        have hω_norm : ‖ω‖ = 1 := by
          simp [ω, Complex.norm_real, div_self (ne_of_gt hnz_pos)]
        refine ⟨ω, ![0, 0, ‖z‖], hω_norm, ?_⟩
        have hz_eq : z = ω * ((‖z‖ : ℂ) * Complex.I) := by
          dsimp [ω]
          field_simp [hnz_ne]
          ring_nf
          rw [Complex.I_sq]
          ring
        conv_lhs => rw [hXeq, hx0, hy0, zero_smul, zero_smul, zero_add, zero_add, hz_eq]
        ext i j
        simp only [E, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Complex.ofReal_zero, zero_mul, zero_add]
        ring
  -- Step 3: Spectral decomposition of the 3×3 real PSD matrix G = ∑ w_a r_a r_aᵀ
  rcases hmu with ⟨M₀, w, U, hw_pos, hw_sum, hU, hΦ⟩
  have hU_mem : ∀ k : Fin M₀, U k ∈ krausSubspace Φ := by
    intro k
    rw [krausSubspace_eq_span_range hw_pos hΦ]
    exact Submodule.subset_span ⟨k, rfl⟩
  choose ω r hω_norm hU_eq using fun k => hexists_real_coord (U k) (hU_mem k) (hU k)
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    ∑ k : Fin M₀, w k • Matrix.vecMulVec (r k) (r k)
  have hGh : G.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp [G, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, mul_comm]
  let U_G : Matrix (Fin 3) (Fin 3) ℝ := (hGh.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  let lam : Fin 3 → ℝ := hGh.eigenvalues
  have hUtU : U_Gᵀ * U_G = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hGh.eigenvectorUnitary.2
    simpa only [U_G, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hG_spec : G = ∑ j : Fin 3, lam j •
      Matrix.vecMulVec (fun i => U_G i j) (fun i => U_G i j) := by
    have hsp := hGh.spectral_theorem
    have hmat : G = U_G * Matrix.diagonal lam * U_Gᵀ := by
      simpa only [U_G, lam, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc,
        Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using hsp
    rw [hmat]
    ext i l
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    have hinner : ∀ j : Fin 3,
        (∑ m : Fin 3, U_G i m * if m = j then lam m else 0) = U_G i j * lam j := by
      intro j
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hmj; simp [hmj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hlam_nonneg : ∀ j : Fin 3, 0 ≤ lam j := by
    intro j
    let v : Fin 3 → ℝ := fun i => U_G i j
    have hGv : dotProduct v (G.mulVec v) = lam j := by
      have hv_orth : ∀ k : Fin 3, ∑ i : Fin 3, v i * U_G i k = if j = k then 1 else 0 := by
        intro k
        have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j k) hUtU
        simpa [v, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
      rw [hG_spec]
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply]
      calc ∑ i, v i * ∑ l, (∑ k, lam k * (U_G i k * U_G l k)) * v l
          = ∑ k, lam k * ((∑ i, v i * U_G i k) * (∑ l, v l * U_G l k)) := by
            trans ∑ i, ∑ l, ∑ k, lam k * ((v i * U_G i k) * (v l * U_G l k))
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
            · trans ∑ k, ∑ i, ∑ l, lam k * ((v i * U_G i k) * (v l * U_G l k))
              · calc ∑ i, ∑ l, ∑ k, _ = ∑ i, ∑ k, ∑ l, _ :=
                      Finset.sum_congr rfl fun i _ => Finset.sum_comm
                  _ = ∑ k, ∑ i, ∑ l, _ := Finset.sum_comm
              · refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ k, lam k * ((if j = k then 1 else 0) * (if j = k then 1 else 0)) := by
            refine Finset.sum_congr rfl fun k _ => by rw [hv_orth k]
        _ = lam j := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [Ne.symm hkj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← hGv]
    have hpsd : dotProduct v (G.mulVec v) = ∑ k : Fin M₀, w k * (dotProduct v (r k)) ^ 2 := by
      simp only [G, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply]
      calc ∑ i, v i * ∑ l, (∑ k, w k * (r k i * r k l)) * v l
          = ∑ k, ∑ i, ∑ l, w k * ((v i * r k i) * (v l * r k l)) := by
            trans ∑ i, ∑ l, ∑ k, w k * ((v i * r k i) * (v l * r k l))
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
            · calc ∑ i, ∑ l, ∑ k, _ = ∑ i, ∑ k, ∑ l, _ :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ k, ∑ i, ∑ l, _ := Finset.sum_comm
        _ = ∑ k, w k * (∑ i, v i * r k i) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
    rw [hpsd]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (le_of_lt (hw_pos k)) (sq_nonneg _)
  -- Filter to positive eigenvalues j ∈ Tpos
  let Tpos : Finset (Fin 3) := Finset.univ.filter fun j => 0 < lam j
  have hTcard : Tpos.card ≤ 3 := by
    calc Tpos.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 3 := Fintype.card_fin 3
  let eT : Fin Tpos.card ≃ { j : Fin 3 // j ∈ Tpos } := (Finset.equivFin Tpos).symm
  let vcol : Fin 3 → Fin 3 → ℝ := fun j i => U_G i j
  have hvcol_ne : ∀ j : Fin 3, vcol j ≠ 0 := by
    intro j h0
    have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j j) hUtU
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
    have hzero : ∑ i : Fin 3, U_G i j * U_G i j = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : U_G i j = 0 := congrFun h0 i
      simp [hi]
    linarith
  let α : Fin 3 → ℝ := fun j =>
    (vcol j 0) ^ 2 + (vcol j 1) ^ 2 + (vcol j 2) ^ 2 + c * vcol j 1 * vcol j 2
  have hα_pos : ∀ j : Fin 3, 0 < α j := fun j => hq_pos (vcol j) (hvcol_ne j)
  let Yj : Fin 3 → Matrix (Fin d) (Fin d) ℂ := fun j =>
    (vcol j 0 : ℂ) • E 0 + (vcol j 1 : ℂ) • E 1 + (vcol j 2 : ℂ) • E 2
  let Vj : Fin 3 → Matrix (Fin d) (Fin d) ℂ := fun j =>
    ((Real.sqrt (α j) : ℂ)⁻¹) • Yj j
  have hVj_unit : ∀ j : Fin 3, IsUnitary (Vj j) := by
    intro j
    apply isUnitary_of_conjTranspose_mul_eq_one
    dsimp [Vj]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hY_mul (vcol j)]
    rw [smul_smul]
    have hsq : ((Real.sqrt (α j) : ℂ)⁻¹) * star ((Real.sqrt (α j) : ℂ)⁻¹) * (α j : ℂ) = 1 := by
      have hpos := hα_pos j
      have hsqR : Real.sqrt (α j) * Real.sqrt (α j) = α j := Real.mul_self_sqrt (le_of_lt hpos)
      have hne : (Real.sqrt (α j) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
      simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have hsqC : (Real.sqrt (α j) : ℂ) * (Real.sqrt (α j) : ℂ) = (α j : ℂ) := by
        exact_mod_cast hsqR
      rw [← hsqC]
      field_simp [hne]
    rw [mul_comm (star _) _, hsq, one_smul]
  -- Channel equality for all X
  have hchan : ∀ X : Matrix (Fin d) (Fin d) ℂ,
      Φ X = ∑ b : Fin Tpos.card,
        ((lam (eT b).1 * α (eT b).1 : ℝ) : ℂ) • (Vj (eT b).1 * X * (Vj (eT b).1)ᴴ) := by
    intro X
    have hterm : ∀ j : Fin 3,
        ((lam j * α j : ℝ) : ℂ) • (Vj j * X * (Vj j)ᴴ) =
          (lam j : ℂ) • (Yj j * X * (Yj j)ᴴ) := by
      intro j
      dsimp [Vj]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hpos := hα_pos j
      have hsqC : (Real.sqrt (α j) : ℂ) * (Real.sqrt (α j) : ℂ) = (α j : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (le_of_lt hpos)
      have hne : (Real.sqrt (α j) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
      ext p q
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul,
        Complex.star_def, map_inv₀, Complex.conj_ofReal]
      rw [← hsqC]
      field_simp [hne]
    have hsum_T : ∑ b : Fin Tpos.card,
          ((lam (eT b).1 * α (eT b).1 : ℝ) : ℂ) • (Vj (eT b).1 * X * (Vj (eT b).1)ᴴ) =
        ∑ j : Fin 3, (lam j : ℂ) • (Yj j * X * (Yj j)ᴴ) := by
      calc ∑ b : Fin Tpos.card,
            ((lam (eT b).1 * α (eT b).1 : ℝ) : ℂ) • (Vj (eT b).1 * X * (Vj (eT b).1)ᴴ)
          = ∑ b : Fin Tpos.card, (lam (eT b).1 : ℂ) • (Yj (eT b).1 * X * (Yj (eT b).1)ᴴ) :=
            Finset.sum_congr rfl fun b _ => hterm (eT b).1
        _ = ∑ j : { j : Fin 3 // j ∈ Tpos }, (lam j.1 : ℂ) • (Yj j.1 * X * (Yj j.1)ᴴ) :=
            Fintype.sum_equiv eT _ _ (fun _ => rfl)
        _ = ∑ j ∈ Tpos, (lam j : ℂ) • (Yj j * X * (Yj j)ᴴ) :=
            Finset.sum_coe_sort Tpos (fun j => (lam j : ℂ) • (Yj j * X * (Yj j)ᴴ))
        _ = ∑ j : Fin 3, (lam j : ℂ) • (Yj j * X * (Yj j)ᴴ) := by
            refine Finset.sum_subset (Finset.subset_univ Tpos) fun j _ hj => ?_
            have h0 : lam j = 0 := le_antisymm (not_lt.mp (by simpa [Tpos] using hj)) (hlam_nonneg j)
            rw [h0, Complex.ofReal_zero, zero_smul]
    rw [hsum_T, hΦ X]
    -- Expand both sides in terms of G_{p, q} • (E p * X * (E q)ᴴ)
    have hYj_expand : ∀ rv : Fin 3 → ℝ,
        ((rv 0 : ℂ) • E 0 + (rv 1 : ℂ) • E 1 + (rv 2 : ℂ) • E 2) * X *
          ((rv 0 : ℂ) • E 0 + (rv 1 : ℂ) • E 1 + (rv 2 : ℂ) • E 2)ᴴ =
          ∑ p : Fin 3, ∑ q : Fin 3, ((rv p * rv q : ℝ) : ℂ) • (E p * X * (E q)ᴴ) := by
      intro rv
      have hsumE : (rv 0 : ℂ) • E 0 + (rv 1 : ℂ) • E 1 + (rv 2 : ℂ) • E 2 =
          ∑ p : Fin 3, (rv p : ℂ) • E p := by simp [Fin.sum_univ_three]
      rw [hsumE]
      simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
        Finset.mul_sum, Complex.star_def, Complex.conj_ofReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul, Matrix.mul_assoc]
      congr 1; ring
    have hLHS : ∑ k : Fin M₀, (w k : ℂ) • (U k * X * (U k)ᴴ) =
        ∑ p : Fin 3, ∑ q : Fin 3, ((G p q : ℝ) : ℂ) • (E p * X * (E q)ᴴ) := by
      have hphase : ∀ k : Fin M₀, U k * X * (U k)ᴴ =
          ∑ p : Fin 3, ∑ q : Fin 3, ((r k p * r k q : ℝ) : ℂ) • (E p * X * (E q)ᴴ) := by
        intro k
        rw [hU_eq k, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          smul_smul]
        have hω1 : ω k * star (ω k) = 1 := by
          rw [mul_star_self_eq_normSq, Complex.normSq_eq_norm_sq, hω_norm k]; norm_num
        rw [mul_comm (star _) _, hω1, one_smul]
        exact hYj_expand (r k)
      simp_rw [hphase, Finset.smul_sum]
      calc ∑ k, ∑ p, ∑ q, (w k : ℂ) • (((r k p * r k q : ℝ) : ℂ) • (E p * X * (E q)ᴴ))
          = ∑ p, ∑ q, ∑ k, ((w k * (r k p * r k q) : ℝ) : ℂ) • (E p * X * (E q)ᴴ) := by
            trans ∑ p, ∑ k, ∑ q, (w k : ℂ) • (((r k p * r k q : ℝ) : ℂ) • (E p * X * (E q)ᴴ))
            · exact Finset.sum_comm
            · refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => ?_
              rw [smul_smul, ← Complex.ofReal_mul]
        _ = ∑ p, ∑ q, ((G p q : ℝ) : ℂ) • (E p * X * (E q)ᴴ) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            rw [← Finset.sum_smul]
            congr 1
            simp only [G, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              Matrix.vecMulVec_apply, Complex.ofReal_sum]
    have hRHS : ∑ j : Fin 3, (lam j : ℂ) • (Yj j * X * (Yj j)ᴴ) =
        ∑ p : Fin 3, ∑ q : Fin 3, ((G p q : ℝ) : ℂ) • (E p * X * (E q)ᴴ) := by
      simp_rw [Yj, hYj_expand, Finset.smul_sum]
      calc ∑ j, ∑ p, ∑ q, (lam j : ℂ) • (((vcol j p * vcol j q : ℝ) : ℂ) • (E p * X * (E q)ᴴ))
          = ∑ p, ∑ q, ∑ j, ((lam j * (vcol j p * vcol j q) : ℝ) : ℂ) • (E p * X * (E q)ᴴ) := by
            trans ∑ p, ∑ j, ∑ q, (lam j : ℂ) • (((vcol j p * vcol j q : ℝ) : ℂ) • (E p * X * (E q)ᴴ))
            · exact Finset.sum_comm
            · refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => ?_
              rw [smul_smul, ← Complex.ofReal_mul]
        _ = ∑ p, ∑ q, ((G p q : ℝ) : ℂ) • (E p * X * (E q)ᴴ) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            rw [← Finset.sum_smul]
            congr 1
            rw [hG_spec]
            simp only [vcol, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              Matrix.vecMulVec_apply, Complex.ofReal_sum]
    rw [hLHS, hRHS]
  -- Weights sum to 1 by evaluating Φ(1) = 1
  have hsum_one : ∑ b : Fin Tpos.card, lam (eT b).1 * α (eT b).1 = 1 := by
    have h1 := hchan 1
    have hΦ1 : Φ 1 = 1 := by
      rw [hΦ 1]
      have hterms : ∀ k : Fin M₀, (w k : ℂ) • (U k * 1 * (U k)ᴴ) = (w k : ℂ) • 1 := fun k => by
        rw [Matrix.mul_one, (hU k).1]
      simp_rw [hterms, ← Finset.sum_smul, ← Complex.ofReal_sum, hw_sum, Complex.ofReal_one, one_smul]
    rw [hΦ1] at h1
    have hrhs : ∑ b : Fin Tpos.card,
        ((lam (eT b).1 * α (eT b).1 : ℝ) : ℂ) • (Vj (eT b).1 * 1 * (Vj (eT b).1)ᴴ) =
        (((∑ b : Fin Tpos.card, lam (eT b).1 * α (eT b).1 : ℝ) : ℂ)) •
          (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have hterms : ∀ b : Fin Tpos.card,
          ((lam (eT b).1 * α (eT b).1 : ℝ) : ℂ) • (Vj (eT b).1 * 1 * (Vj (eT b).1)ᴴ) =
            ((lam (eT b).1 * α (eT b).1 : ℝ) : ℂ) • 1 := fun b => by
        rw [Matrix.mul_one, (hVj_unit (eT b).1).1]
      simp_rw [hterms, ← Finset.sum_smul, ← Complex.ofReal_sum]
    rw [hrhs] at h1
    have hdiff : ((((∑ b : Fin Tpos.card, lam (eT b).1 * α (eT b).1 : ℝ) : ℂ) - 1)) •
        (1 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    have hC : ((∑ b : Fin Tpos.card, lam (eT b).1 * α (eT b).1 : ℝ) : ℂ) = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right h1_ne)
    exact_mod_cast hC
  exact ⟨Tpos.card, hTcard, fun b => lam (eT b).1 * α (eT b).1, fun b => Vj (eT b).1,
    fun b => mul_pos (Finset.mem_filter.mp (eT b).2).2 (hα_pos (eT b).1),
    hsum_one, fun b => hVj_unit (eT b).1, hchan⟩

end MaximumMixedUnitaryRankChoiThree
