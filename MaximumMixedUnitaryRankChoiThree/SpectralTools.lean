/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import MaximumMixedUnitaryRankChoiThree.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Tools for Finite-Dimensional Complex Matrices

Pure-kernel proofs of four core spectral theorems over `ℂ`, plus an eigenprojection
decomposition helper for unitary matrices:
1. `exists_unitary_first_col`: Householder extension of any unit vector in `ℂ^{n+1}` to a
   unitary matrix whose first column is that vector.
2. `exists_unitary_zero_diag_of_trace_zero`: Every traceless matrix `X ∈ M_n(ℂ)` is unitarily
   similar to a matrix with zero diagonal.
3. `exists_unitary_simul_diag_two`: Any two commuting unitary matrices in `M_d(ℂ)` are
   simultaneously unitarily diagonalizable.
4. `exists_unitary_diag_of_isUnitary`: Any unitary matrix in `M_d(ℂ)` is unitarily
   diagonalizable with unit-modulus eigenvalues.
5. `unitaryEigenproj` and `exists_unitary_eigenproj_decomp`: Spectral eigenprojection
   decomposition of a unitary matrix.
-/

@[expose] public section

namespace MaximumMixedUnitaryRankChoiThree

open scoped BigOperators Matrix

/-! ### Section 1: Private complex, unitary, and block-diagonal helpers -/

private lemma star_mul_self_eq_normSq_local (z : ℂ) :
    star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

private lemma star_mul_self_eq_norm_sq_local (z : ℂ) :
    star z * z = ((‖z‖ : ℂ) ^ 2) := by
  rw [star_mul_self_eq_normSq_local, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma norm_eq_one_iff_star_mul_self (z : ℂ) :
    ‖z‖ = 1 ↔ star z * z = 1 := by
  constructor
  · intro h
    rw [star_mul_self_eq_norm_sq_local, h]
    norm_num
  · intro h
    have hsq_c : ((‖z‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
      push_cast
      rw [← star_mul_self_eq_norm_sq_local, h]
    have hsq : ‖z‖ ^ 2 = 1 := by exact_mod_cast hsq_c
    nlinarith [norm_nonneg z]

private lemma isUnitary_one_local {d : ℕ} :
    IsUnitary (1 : Matrix (Fin d) (Fin d) ℂ) := by
  simp [IsUnitary]

private lemma isUnitary_conjTranspose_local {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : IsUnitary U) : IsUnitary Uᴴ := by
  refine ⟨?_, ?_⟩
  · simpa [Matrix.conjTranspose_conjTranspose] using hU.2
  · simpa [Matrix.conjTranspose_conjTranspose] using hU.1

private lemma isUnitary_mul_local {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℂ}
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

private lemma isUnitary_conj_local {d : ℕ} {W U : Matrix (Fin d) (Fin d) ℂ}
    (hW : IsUnitary W) (hU : IsUnitary U) : IsUnitary (Wᴴ * U * W) :=
  isUnitary_mul_local (isUnitary_mul_local (isUnitary_conjTranspose_local hW) hU) hW

private lemma isUnitary_smul_local {d : ℕ} {α : ℂ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hα : star α * α = 1) (hU : IsUnitary U) : IsUnitary (α • U) := by
  have hα' : α * star α = 1 := by rw [mul_comm, hα]
  refine ⟨?_, ?_⟩
  · calc (α • U) * (α • U)ᴴ = (α * star α) • (U * Uᴴ) := by
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
      _ = 1 := by rw [hα', hU.1, one_smul]
  · calc (α • U)ᴴ * (α • U) = (star α * α) • (Uᴴ * U) := by
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [hα, hU.2, one_smul]

private lemma trace_conj_of_isUnitary {d : ℕ} {W : Matrix (Fin d) (Fin d) ℂ}
    (hW : IsUnitary W) (A : Matrix (Fin d) (Fin d) ℂ) :
    (Wᴴ * A * W).trace = A.trace := by
  calc (Wᴴ * A * W).trace = (W * (Wᴴ * A)).trace := Matrix.trace_mul_comm (Wᴴ * A) W
    _ = ((W * Wᴴ) * A).trace := by rw [Matrix.mul_assoc]
    _ = A.trace := by rw [hW.1, Matrix.one_mul]

private lemma dotProduct_star_mulVec_left {d : ℕ}
    (W : Matrix (Fin d) (Fin d) ℂ) (y z : Fin d → ℂ) :
    dotProduct (star (W.mulVec y)) z = dotProduct (star y) (Wᴴ.mulVec z) := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
    star_sum, star_mul']
  calc ∑ i, (∑ j, star (W i j) * star (y j)) * z i
      = ∑ i, ∑ j, star (y j) * (star (W i j) * z i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j, ∑ i, star (y j) * (star (W i j) * z i) := Finset.sum_comm
    _ = ∑ j, star (y j) * ∑ i, star (W i j) * z i := by
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm

private lemma dotProduct_star_mulVec_conj {d : ℕ}
    (W A : Matrix (Fin d) (Fin d) ℂ) (y : Fin d → ℂ) :
    dotProduct (star (W.mulVec y)) (A.mulVec (W.mulVec y)) =
      dotProduct (star y) ((Wᴴ * A * W).mulVec y) := by
  rw [dotProduct_star_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma hermitian_quadForm_star_eq_self {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : Hᴴ = H) (u : Fin d → ℂ) :
    star (dotProduct (star u) (H.mulVec u)) = dotProduct (star u) (H.mulVec u) := by
  have hHij : ∀ i j, star (H i j) = H j i := fun i j => by
    have := congrFun (congrFun hH j) i
    simpa [Matrix.conjTranspose_apply] using this
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, star_sum, star_mul', star_star]
  calc ∑ i, u i * ∑ j, star (H i j) * star (u j)
      = ∑ i, ∑ j, star (u j) * (H j i * u i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [hHij i j]; ring
    _ = ∑ j, ∑ i, star (u j) * (H j i * u i) := Finset.sum_comm
    _ = ∑ j, star (u j) * ∑ i, H j i * u i := by
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm

private lemma eq_zero_of_star_eq_self_of_re_eq_zero {z : ℂ}
    (hstar : star z = z) (hre : z.re = 0) : z = 0 := by
  apply Complex.ext
  · simpa using hre
  · have him : (star z).im = z.im := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    simp only [Complex.zero_im]
    linarith

/-- Block-diagonal `(n + 1) × (n + 1)` matrix `diag(μ, B)`. -/
private def blockDiagOne {n : ℕ} (μ : ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases μ (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => B i' j') j) i

private lemma blockDiagOne_zero_zero {n : ℕ} (μ : ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    blockDiagOne μ B 0 0 = μ := rfl

private lemma blockDiagOne_zero_succ {n : ℕ} (μ : ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    blockDiagOne μ B 0 j.succ = 0 := rfl

private lemma blockDiagOne_succ_zero {n : ℕ} (μ : ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    blockDiagOne μ B i.succ 0 = 0 := rfl

private lemma blockDiagOne_succ_succ {n : ℕ} (μ : ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    blockDiagOne μ B i.succ j.succ = B i j := rfl

private lemma blockDiagOne_conjTranspose {n : ℕ} (μ : ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    (blockDiagOne μ B)ᴴ = blockDiagOne (star μ) Bᴴ := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · simp [Matrix.conjTranspose_apply, blockDiagOne_zero_zero]
  · intro j'; simp [Matrix.conjTranspose_apply, blockDiagOne_zero_succ, blockDiagOne_succ_zero]
  · intro i'; simp [Matrix.conjTranspose_apply, blockDiagOne_zero_succ, blockDiagOne_succ_zero]
  · intro i' j'; simp [Matrix.conjTranspose_apply, blockDiagOne_succ_succ]

private lemma blockDiagOne_mul {n : ℕ} (μ₁ μ₂ : ℂ) (B₁ B₂ : Matrix (Fin n) (Fin n) ℂ) :
    blockDiagOne μ₁ B₁ * blockDiagOne μ₂ B₂ = blockDiagOne (μ₁ * μ₂) (B₁ * B₂) := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, blockDiagOne_zero_zero, blockDiagOne_zero_succ,
      blockDiagOne_succ_zero]
  · intro j'
    simp [Matrix.mul_apply, Fin.sum_univ_succ, blockDiagOne_zero_zero, blockDiagOne_zero_succ]
  · intro i'
    simp [Matrix.mul_apply, Fin.sum_univ_succ, blockDiagOne_zero_zero, blockDiagOne_succ_zero]
  · intro i' j'
    simp [Matrix.mul_apply, Fin.sum_univ_succ, blockDiagOne_zero_succ, blockDiagOne_succ_zero,
      blockDiagOne_succ_succ]

private lemma blockDiagOne_one {n : ℕ} :
    blockDiagOne 1 (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · simp [blockDiagOne_zero_zero]
  · intro j'; simp [blockDiagOne_zero_succ, Ne.symm (Fin.succ_ne_zero j')]
  · intro i'; simp [blockDiagOne_succ_zero, Fin.succ_ne_zero]
  · intro i' j'; simp [blockDiagOne_succ_succ, Matrix.one_apply]

private lemma blockDiagOne_diagonal {n : ℕ} (μ : ℂ) (d : Fin n → ℂ) :
    blockDiagOne μ (Matrix.diagonal d) = Matrix.diagonal (Fin.cons μ d) := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · simp [blockDiagOne_zero_zero]
  · intro j'; simp [blockDiagOne_zero_succ, Ne.symm (Fin.succ_ne_zero j')]
  · intro i'; simp [blockDiagOne_succ_zero]
  · intro i' j'; simp [blockDiagOne_succ_succ, Matrix.diagonal_apply]

private lemma isUnitary_blockDiagOne {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsUnitary W) : IsUnitary (blockDiagOne 1 W) := by
  refine ⟨?_, ?_⟩
  · rw [blockDiagOne_conjTranspose, blockDiagOne_mul, star_one, mul_one, hW.1, blockDiagOne_one]
  · rw [blockDiagOne_conjTranspose, blockDiagOne_mul, star_one, mul_one, hW.2, blockDiagOne_one]

private lemma eq_blockDiagOne_of_zero_border {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {μ : ℂ}
    (h00 : M 0 0 = μ) (hcol : ∀ i : Fin n, M i.succ 0 = 0)
    (hrow : ∀ j : Fin n, M 0 j.succ = 0) :
    M = blockDiagOne μ (M.submatrix Fin.succ Fin.succ) := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · simp [h00, blockDiagOne_zero_zero]
  · intro j'; simp [hrow j', blockDiagOne_zero_succ]
  · intro i'; simp [hcol i', blockDiagOne_succ_zero]
  · intro i' j'; simp [blockDiagOne_succ_succ]

private lemma isUnitary_of_blockDiagOne {n : ℕ} {μ : ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (h : IsUnitary (blockDiagOne μ B)) : IsUnitary B := by
  refine ⟨?_, ?_⟩
  · ext i j
    have h1 := congrFun (congrFun h.1 i.succ) j.succ
    rw [blockDiagOne_conjTranspose, blockDiagOne_mul, blockDiagOne_succ_succ] at h1
    simpa [Matrix.one_apply] using h1
  · ext i j
    have h2 := congrFun (congrFun h.2 i.succ) j.succ
    rw [blockDiagOne_conjTranspose, blockDiagOne_mul, blockDiagOne_succ_succ] at h2
    simpa [Matrix.one_apply] using h2

private lemma comm_of_blockDiagOne {n : ℕ} {μ₁ μ₂ : ℂ}
    {B₁ B₂ : Matrix (Fin n) (Fin n) ℂ}
    (h : blockDiagOne μ₁ B₁ * blockDiagOne μ₂ B₂ = blockDiagOne μ₂ B₂ * blockDiagOne μ₁ B₁) :
    B₁ * B₂ = B₂ * B₁ := by
  ext i j
  have hij := congrFun (congrFun h i.succ) j.succ
  simpa only [blockDiagOne_mul, blockDiagOne_succ_succ] using hij

private lemma hermitian_of_blockDiagOne {n : ℕ} {μ : ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (h : (blockDiagOne μ B)ᴴ = blockDiagOne μ B) : Bᴴ = B := by
  ext i j
  have hij := congrFun (congrFun h i.succ) j.succ
  simpa only [blockDiagOne_conjTranspose, blockDiagOne_succ_succ] using hij

private lemma conj_blockDiagOne_diag_zero {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ((blockDiagOne 1 W)ᴴ * A * blockDiagOne 1 W) 0 0 = A 0 0 := by
  rw [blockDiagOne_conjTranspose]
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, blockDiagOne_zero_zero, blockDiagOne_zero_succ,
    blockDiagOne_succ_zero, star_one, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero]

private lemma conj_blockDiagOne_diag_succ {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : Fin n) :
    ((blockDiagOne 1 W)ᴴ * A * blockDiagOne 1 W) k.succ k.succ =
      (Wᴴ * (A.submatrix Fin.succ Fin.succ) * W) k k := by
  rw [blockDiagOne_conjTranspose]
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, blockDiagOne_succ_zero, blockDiagOne_zero_succ,
    blockDiagOne_succ_succ, Matrix.submatrix_apply, zero_mul, mul_zero, zero_add]

/-! ### Section 2: Theorem 1 — Householder Extension of a Unit Vector -/

/-- Every unit vector `v : Fin (n + 1) → ℂ` extends via a Householder reflection to a unitary
matrix `V` whose first column is `v`. -/
theorem exists_unitary_first_col {n : ℕ} (v : Fin (n + 1) → ℂ)
    (hv : ∑ i : Fin (n + 1), star (v i) * v i = 1) :
    ∃ V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      IsUnitary V ∧ ∀ i : Fin (n + 1), V i 0 = v i := by
  let α : ℂ := if v 0 = 0 then 1 else -(star (v 0) / (‖v 0‖ : ℂ))
  have hα_mul : star α * α = 1 := by
    by_cases h0 : v 0 = 0
    · simp [α, h0]
    · have hnorm_ne : (‖v 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have hstar_norm : star (‖v 0‖ : ℂ) = (‖v 0‖ : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hsq : v 0 * star (v 0) = (‖v 0‖ : ℂ) ^ 2 := by
        rw [mul_comm, star_mul_self_eq_norm_sq_local]
      simp only [α, h0, ↓reduceIte, star_neg, star_div₀, star_star, hstar_norm, neg_mul_neg]
      field_simp [hnorm_ne]
      exact hsq
  have hα_mul' : α * star α = 1 := by rw [mul_comm, hα_mul]
  let w : Fin (n + 1) → ℂ := fun i => α * v i
  have hw0 : w 0 = -(‖v 0‖ : ℂ) := by
    by_cases h0 : v 0 = 0
    · simp [w, α, h0]
    · have hnorm_ne : (‖v 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have hsq : star (v 0) * v 0 = (‖v 0‖ : ℂ) ^ 2 := star_mul_self_eq_norm_sq_local (v 0)
      simp only [w, α, h0, ↓reduceIte]
      rw [neg_mul, div_mul_eq_mul_div, hsq, sq, mul_div_cancel_right₀ _ hnorm_ne]
  have hw_norm : ∑ i : Fin (n + 1), star (w i) * w i = 1 := by
    calc ∑ i : Fin (n + 1), star (w i) * w i
        = ∑ i : Fin (n + 1), (star α * α) * (star (v i) * v i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [w, star_mul']; ring
      _ = ∑ i : Fin (n + 1), star (v i) * v i := by simp_rw [hα_mul, one_mul]
      _ = 1 := hv
  let e0 : Fin (n + 1) → ℂ := Pi.single 0 1
  let u : Fin (n + 1) → ℂ := fun i => w i - e0 i
  let r : ℝ := 1 + ‖v 0‖
  have hr_pos : 0 < r := by positivity
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  let c : ℂ := 2 * (r : ℂ)
  have hc_ne : c ≠ 0 := mul_ne_zero two_ne_zero hr_ne
  have hstar_c : star c = c := by
    simp only [c, star_mul', Complex.star_def, map_ofNat, Complex.conj_ofReal]
  have hu0 : u 0 = -(r : ℂ) := by
    simp only [u, e0, Pi.single_eq_same, hw0, r]
    push_cast
    ring
  have hstar_u0 : star (u 0) = -(r : ℂ) := by
    rw [hu0, star_neg, Complex.star_def, Complex.conj_ofReal]
  have hu_norm : ∑ i : Fin (n + 1), star (u i) * u i = c := by
    have h1 : ∑ i : Fin (n + 1), star (w i) * e0 i = -(‖v 0‖ : ℂ) := by
      simp [e0, Pi.single_apply, hw0, Complex.conj_ofReal]
    have h2 : ∑ i : Fin (n + 1), star (e0 i) * w i = -(‖v 0‖ : ℂ) := by
      simp [e0, Pi.single_apply, hw0]
    have h3 : ∑ i : Fin (n + 1), star (e0 i) * e0 i = 1 := by
      simp [e0, Pi.single_apply]
    calc ∑ i : Fin (n + 1), star (u i) * u i
        = ∑ i : Fin (n + 1),
            (star (w i) * w i - star (w i) * e0 i - star (e0 i) * w i + star (e0 i) * e0 i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [u, star_sub]; ring
      _ = (∑ i, star (w i) * w i) - (∑ i, star (w i) * e0 i) -
            (∑ i, star (e0 i) * w i) + (∑ i, star (e0 i) * e0 i) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = 1 - -(‖v 0‖ : ℂ) - -(‖v 0‖ : ℂ) + 1 := by rw [hw_norm, h1, h2, h3]
      _ = c := by simp only [c, r]; push_cast; ring
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.vecMulVec u (star u)
  have hM_herm : Mᴴ = M := by
    ext i j
    simp [M, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul', mul_comm]
  have hM_sq : M * M = c • M := by
    ext i j
    simp only [M, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul]
    calc ∑ k : Fin (n + 1), u i * star (u k) * (u k * star (u j))
        = u i * (∑ k : Fin (n + 1), star (u k) * u k) * star (u j) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = c * (u i * star (u j)) := by rw [hu_norm]; ring
  let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := 1 - (2 / c) • M
  have hH_herm : Hᴴ = H := by
    simp only [H, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      hM_herm, star_div₀, hstar_c, Complex.star_def, map_ofNat]
  have hH_sq : H * H = 1 := by
    have hcoeff : -(2 / c) - 2 / c + (2 / c) * (2 / c) * c = 0 := by
      field_simp [hc_ne]; ring
    simp only [H, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hM_sq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (M i j) * hcoeff
  have hH_unit : IsUnitary H := ⟨by rw [hH_herm]; exact hH_sq, by rw [hH_herm]; exact hH_sq⟩
  have hH_col0 : ∀ i : Fin (n + 1), H i 0 = w i := by
    intro i
    have hfactor : (2 / c) * star (u 0) = -1 := by
      rw [hstar_u0]
      simp only [c]
      field_simp [hr_ne]
    have h1_e0 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 = e0 i := by
      simp [e0, Matrix.one_apply, Pi.single_apply]
    simp only [H, M, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, h1_e0]
    calc e0 i - 2 / c * (u i * star (u 0))
        = e0 i - ((2 / c) * star (u 0)) * u i := by ring
      _ = e0 i - (-1) * (w i - e0 i) := by rw [hfactor]
      _ = w i := by ring
  refine ⟨star α • H, isUnitary_smul_local (by simpa using hα_mul') hH_unit, ?_⟩
  intro i
  simp only [Matrix.smul_apply, smul_eq_mul, hH_col0 i, w]
  calc star α * (α * v i) = (star α * α) * v i := by ring
    _ = v i := by rw [hα_mul, one_mul]

/-! ### Section 3: Eigenvector Normalization and Block-Diagonalization Helpers -/

private lemma normalize_nonzero_vec {n : ℕ} (v₀ : Fin (n + 1) → ℂ) (hv₀ : v₀ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∑ i : Fin (n + 1), star ((c • v₀) i) * (c • v₀) i = 1 := by
  let r : ℝ := ∑ i : Fin (n + 1), Complex.normSq (v₀ i)
  have hr_pos : 0 < r := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, v₀ i₀ ≠ 0 := Function.ne_iff.mp hv₀
    exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (v₀ i))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  let s : ℝ := Real.sqrt r
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  refine ⟨(s : ℂ)⁻¹, inv_ne_zero hs_ne, ?_⟩
  have hstar_s : star ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hss : (s : ℂ) * (s : ℂ) = (r : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hr_pos.le
  calc ∑ i : Fin (n + 1), star (((s : ℂ)⁻¹ • v₀) i) * (((s : ℂ)⁻¹ • v₀) i)
      = ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) * ∑ i : Fin (n + 1), star (v₀ i) * v₀ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, star_mul', hstar_s]; ring
    _ = ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) * (r : ℂ) := by
          congr 1
          simp only [r, Complex.ofReal_sum, star_mul_self_eq_normSq_local]
    _ = 1 := by
          rw [← hss]
          field_simp [hs_ne]

private lemma exists_common_unit_eigenvector {n : ℕ}
    (U V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hcomm : U * V = V * U) :
    ∃ (v : Fin (n + 1) → ℂ) (μ ν : ℂ),
      (∑ i : Fin (n + 1), star (v i) * v i = 1) ∧
      U.mulVec v = μ • v ∧ V.mulVec v = ν • v := by
  let fU : Module.End ℂ (Fin (n + 1) → ℂ) := U.mulVecLin
  let fV : Module.End ℂ (Fin (n + 1) → ℂ) := V.mulVecLin
  obtain ⟨μ, hμ⟩ := fU.exists_eigenvalue
  let E : Submodule ℂ (Fin (n + 1) → ℂ) := fU.eigenspace μ
  have : Nontrivial E := by
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    exact ⟨⟨⟨x, hx.1⟩, 0, fun h => hx.2 (congrArg Subtype.val h)⟩⟩
  have hVE : ∀ x ∈ E, fV x ∈ E := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    calc fU (fV x) = (U * V).mulVec x := by simp [fU, fV, Matrix.mulVec_mulVec]
      _ = (V * U).mulVec x := by rw [hcomm]
      _ = fV (fU x) := by simp [fU, fV, Matrix.mulVec_mulVec]
      _ = fV (μ • x) := by rw [hx]
      _ = μ • fV x := map_smul fV μ x
  let fVE : Module.End ℂ E :=
    { toFun := fun x => ⟨fV x.1, hVE x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add fV x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul fV c x.1) }
  obtain ⟨ν, hν⟩ := fVE.exists_eigenvalue
  obtain ⟨w, hw⟩ := hν.exists_hasEigenvector
  have hw0 : (w : Fin (n + 1) → ℂ) ≠ 0 := fun h => hw.2 (Subtype.ext h)
  have hUw : U.mulVec w.1 = μ • w.1 := by
    simpa [fU] using (Module.End.mem_eigenspace_iff.mp w.2)
  have hVw : V.mulVec w.1 = ν • w.1 := by
    have h := congrArg Subtype.val hw.apply_eq_smul
    simpa [fVE, fV] using h
  obtain ⟨c, _, hcv⟩ := normalize_nonzero_vec w.1 hw0
  refine ⟨c • w.1, μ, ν, hcv, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, hUw, smul_comm]
  · rw [Matrix.mulVec_smul, hVw, smul_comm]

private lemma conj_col0_of_eigenvector {n : ℕ}
    (A Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (v : Fin (n + 1) → ℂ) (μ : ℂ)
    (hQ : IsUnitary Q) (hQ0 : ∀ i, Q i 0 = v i) (hAv : A.mulVec v = μ • v)
    (i : Fin (n + 1)) :
    (Qᴴ * A * Q) i 0 = μ * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 := by
  calc (Qᴴ * A * Q) i 0
      = ∑ j, (∑ k, star (Q k i) * A k j) * v j := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hQ0]
    _ = ∑ k, star (Q k i) * (A.mulVec v k) := by
          simp only [Matrix.mulVec, dotProduct]
          trans ∑ j, ∑ k, star (Q k i) * (A k j * v j)
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
    _ = μ * ∑ k, star (Q k i) * Q k 0 := by
          rw [hAv, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by
            simp only [Pi.smul_apply, smul_eq_mul, hQ0]; ring
    _ = μ * (Qᴴ * Q) i 0 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = μ * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 := by rw [hQ.2]

private lemma conj_blockDiag_of_eigenvector {n : ℕ}
    (A Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (v : Fin (n + 1) → ℂ) (μ : ℂ)
    (hQ : IsUnitary Q) (hQ0 : ∀ i, Q i 0 = v i)
    (hAv : A.mulVec v = μ • v) (hAhv : Aᴴ.mulVec v = star μ • v) :
    Qᴴ * A * Q = blockDiagOne μ ((Qᴴ * A * Q).submatrix Fin.succ Fin.succ) := by
  apply eq_blockDiagOne_of_zero_border
  · simpa [Matrix.one_apply] using conj_col0_of_eigenvector A Q v μ hQ hQ0 hAv 0
  · intro i
    simpa [Matrix.one_apply, Fin.succ_ne_zero] using
      conj_col0_of_eigenvector A Q v μ hQ hQ0 hAv i.succ
  · intro j
    have hconj : star ((Qᴴ * A * Q) 0 j.succ) = (Qᴴ * Aᴴ * Q) j.succ 0 := by
      have hH : (Qᴴ * A * Q)ᴴ = Qᴴ * Aᴴ * Q := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.conjTranspose_apply, hH]
    have hzero : (Qᴴ * Aᴴ * Q) j.succ 0 = 0 := by
      simpa [Matrix.one_apply, Fin.succ_ne_zero] using
        conj_col0_of_eigenvector Aᴴ Q v (star μ) hQ hQ0 hAhv j.succ
    have hstar0 : star ((Qᴴ * A * Q) 0 j.succ) = 0 := hconj.trans hzero
    simpa using congrArg star hstar0

private lemma unitary_eigenvalue_norm_and_adj {n : ℕ}
    {U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hU : IsUnitary U)
    {v : Fin (n + 1) → ℂ} (hv : ∑ i, star (v i) * v i = 1)
    {μ : ℂ} (hUv : U.mulVec v = μ • v) :
    ‖μ‖ = 1 ∧ Uᴴ.mulVec v = star μ • v := by
  have hμ_mul : star μ * μ = 1 := by
    have h1 : dotProduct (star (U.mulVec v)) (U.mulVec v) = dotProduct (star v) v := by
      rw [dotProduct_star_mulVec_left, Matrix.mulVec_mulVec, hU.2, Matrix.one_mulVec]
    have hv' : dotProduct (star v) v = 1 := hv
    rw [hUv, hv'] at h1
    have h2 : dotProduct (star (μ • v)) (μ • v) = (star μ * μ) * dotProduct (star v) v := by
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2, hv', mul_one] at h1
    exact h1
  refine ⟨(norm_eq_one_iff_star_mul_self μ).mpr hμ_mul, ?_⟩
  calc Uᴴ.mulVec v = Uᴴ.mulVec ((star μ * μ) • v) := by rw [hμ_mul, one_smul]
    _ = star μ • Uᴴ.mulVec (μ • v) := by rw [mul_smul, Matrix.mulVec_smul]
    _ = star μ • Uᴴ.mulVec (U.mulVec v) := by rw [hUv]
    _ = star μ • ((Uᴴ * U).mulVec v) := by rw [Matrix.mulVec_mulVec]
    _ = star μ • v := by rw [hU.2, Matrix.one_mulVec]

private lemma hermitian_eigenvalue_star {n : ℕ}
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hH : Hᴴ = H)
    {v : Fin (n + 1) → ℂ} (hv : ∑ i, star (v i) * v i = 1)
    {μ : ℂ} (hHv : H.mulVec v = μ • v) :
    star μ = μ := by
  have hval : dotProduct (star v) (H.mulVec v) = μ := by
    rw [hHv]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ i, star (v i) * (μ * v i) = μ * ∑ i, star (v i) * v i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = μ := by rw [hv, mul_one]
  have hstar := hermitian_quadForm_star_eq_self hH v
  rw [hval] at hstar
  exact hstar

private lemma exists_unitary_diag_of_isHermitian {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℂ) (hH : Hᴴ = H) :
    ∃ (W : Matrix (Fin d) (Fin d) ℂ) (μ : Fin d → ℂ),
      IsUnitary W ∧ Wᴴ * H * W = Matrix.diagonal μ := by
  induction d with
  | zero =>
      refine ⟨1, Fin.elim0, isUnitary_one_local, ?_⟩
      ext i
      exact Fin.elim0 i
  | succ n ih =>
      obtain ⟨v, μ₀, _, hv, hHv, _⟩ := exists_common_unit_eigenvector H 1 (by simp)
      have hμ₀_star : star μ₀ = μ₀ := hermitian_eigenvalue_star hH hv hHv
      obtain ⟨Q, hQ, hQ0⟩ := exists_unitary_first_col v hv
      have hblock : Qᴴ * H * Q = blockDiagOne μ₀ ((Qᴴ * H * Q).submatrix Fin.succ Fin.succ) :=
        conj_blockDiag_of_eigenvector H Q v μ₀ hQ hQ0 hHv (by rw [hH, hμ₀_star]; exact hHv)
      let H' : Matrix (Fin n) (Fin n) ℂ := (Qᴴ * H * Q).submatrix Fin.succ Fin.succ
      have hQHQ_herm : (Qᴴ * H * Q)ᴴ = Qᴴ * H * Q := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hH]
      have hH'_herm : H'ᴴ = H' := hermitian_of_blockDiagOne (by rwa [← hblock])
      obtain ⟨W', μ', hW', hdiag'⟩ := ih H' hH'_herm
      refine ⟨Q * blockDiagOne 1 W', Fin.cons μ₀ μ',
        isUnitary_mul_local hQ (isUnitary_blockDiagOne hW'), ?_⟩
      calc (Q * blockDiagOne 1 W')ᴴ * H * (Q * blockDiagOne 1 W')
          = (blockDiagOne 1 W')ᴴ * (Qᴴ * H * Q) * blockDiagOne 1 W' := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = blockDiagOne 1 W'ᴴ * blockDiagOne μ₀ H' * blockDiagOne 1 W' := by
              rw [hblock, blockDiagOne_conjTranspose, star_one]
        _ = blockDiagOne μ₀ (W'ᴴ * H' * W') := by
              simp only [blockDiagOne_mul, one_mul, mul_one]
        _ = Matrix.diagonal (Fin.cons μ₀ μ') := by
              rw [hdiag', blockDiagOne_diagonal]

/-! ### Section 4: Theorem 2 — Zero-Diagonal Theorem for Traceless Matrices -/

private def signVec {n : ℕ} (s : Fin (n + 1) → Bool) (i : Fin (n + 1)) : ℂ :=
  if s i then 1 else -1

private lemma star_signVec {n : ℕ} (s : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    star (signVec s i) = signVec s i := by
  cases h : s i <;> simp [signVec, h]

private lemma sum_signVec_mul {n : ℕ} (i j : Fin (n + 1)) (hij : i ≠ j) :
    ∑ s : Fin (n + 1) → Bool, star (signVec s i) * signVec s j = 0 := by
  let flip : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) :=
    fun s => Function.update s i (!s i)
  have hflip_inv : Function.Involutive flip := by
    intro s
    funext k
    by_cases hk : k = i
    · subst hk; simp [flip]
    · simp [flip, hk]
  have hneg : ∑ s : Fin (n + 1) → Bool, star (signVec s i) * signVec s j =
      -(∑ s : Fin (n + 1) → Bool, star (signVec s i) * signVec s j) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Function.Involutive.toPerm flip hflip_inv) _ _ fun s => ?_
    have hi : signVec (flip s) i = -signVec s i := by
      cases h : s i <;> simp [signVec, flip, h]
    have hj : signVec (flip s) j = signVec s j := by
      simp [signVec, flip, hij.symm]
    change star (signVec s i) * signVec s j = -(star (signVec (flip s) i) * signVec (flip s) j)
    rw [star_signVec, star_signVec, hi, hj]
    ring
  have h2 : (2 : ℂ) * ∑ s : Fin (n + 1) → Bool, star (signVec s i) * signVec s j = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma exists_unit_isotropic_vec {n : ℕ}
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (htr : X.trace = 0) :
    ∃ v : Fin (n + 1) → ℂ,
      (∑ i : Fin (n + 1), star (v i) * v i = 1) ∧
      dotProduct (star v) (X.mulVec v) = 0 := by
  let H₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ((2 : ℂ)⁻¹) • (X + Xᴴ)
  let H₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (-(Complex.I / 2)) • (X - Xᴴ)
  have hX_split : X = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((X i j - Xᴴ i j) / 2) * hI2
  have hH₁_herm : H₁ᴴ = H₁ := by
    have hstar2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, map_ofNat]
    simp only [H₁, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, hstar2, add_comm]
  have hH₂_herm : H₂ᴴ = H₂ := by
    have hstarI : star (-(Complex.I / 2)) = Complex.I / 2 := by
      simp; ring
    ext i j
    simp only [H₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, hstarI, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]
    ring
  have htr_adj : Xᴴ.trace = 0 := by
    have h1 : Xᴴ.trace = star X.trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, star_sum]
    rw [h1, htr, star_zero]
  have htr₁ : H₁.trace = 0 := by
    simp only [H₁, Matrix.trace_smul, Matrix.trace_add, htr, htr_adj, add_zero, smul_zero]
  have htr₂ : H₂.trace = 0 := by
    simp only [H₂, Matrix.trace_smul, Matrix.trace_sub, htr, htr_adj, sub_zero, smul_zero]
  obtain ⟨U₀, μ, hU₀, hU₀_diag⟩ := exists_unitary_diag_of_isHermitian H₁ hH₁_herm
  have hμ_sum : ∑ i : Fin (n + 1), μ i = 0 := by
    have hdiag_tr : (Matrix.diagonal μ).trace = ∑ i : Fin (n + 1), μ i := by
      simp [Matrix.trace, Matrix.diag]
    rw [← hdiag_tr, ← hU₀_diag, trace_conj_of_isUnitary hU₀, htr₁]
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U₀ᴴ * H₂ * U₀
  have hK_herm : Kᴴ = K := by
    simp [K, Matrix.conjTranspose_mul, Matrix.mul_assoc, hH₂_herm]
  have hK_tr : K.trace = 0 := by
    rw [trace_conj_of_isUnitary hU₀, htr₂]
  let q : (Fin (n + 1) → ℂ) → ℂ := fun u => dotProduct (star u) (K.mulVec u)
  have hq_sum_zero : ∑ s : Fin (n + 1) → Bool, q (signVec s) = 0 := by
    have hq_expand : ∀ s : Fin (n + 1) → Bool,
        q (signVec s) = ∑ i, ∑ j, K i j * (star (signVec s i) * signVec s j) := by
      intro s
      simp only [q, dotProduct, Pi.star_apply, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hq_expand]
    rw [Finset.sum_comm]
    calc ∑ i, ∑ s : Fin (n + 1) → Bool, ∑ j, K i j * (star (signVec s i) * signVec s j)
        = ∑ i, ∑ j, K i j * (∑ s : Fin (n + 1) → Bool, star (signVec s i) * signVec s j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
      _ = ∑ i, K i i * (Fintype.card (Fin (n + 1) → Bool) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · congr 1
              have hsq : ∀ s : Fin (n + 1) → Bool, star (signVec s i) * signVec s i = 1 := by
                intro s; cases h : s i <;> simp [signVec, h]
              simp_rw [hsq]
              simp
            · intro j _ hji
              rw [sum_signVec_mul i j hji.symm, mul_zero]
            · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = K.trace * (Fintype.card (Fin (n + 1) → Bool) : ℂ) := by
            rw [← Finset.sum_mul]; rfl
      _ = 0 := by rw [hK_tr, zero_mul]
  have hre_sum_zero : ∑ s : Fin (n + 1) → Bool, (q (signVec s)).re = 0 := by
    have h := congrArg Complex.re hq_sum_zero
    simpa [Complex.re_sum] using h
  have hs₁_ex : ∃ s₁ : Fin (n + 1) → Bool, 0 ≤ (q (signVec s₁)).re := by
    by_contra h
    push Not at h
    have hlt : ∑ s : Fin (n + 1) → Bool, (q (signVec s)).re < 0 := by
      have hpos : 0 < ∑ s : Fin (n + 1) → Bool, -(q (signVec s)).re :=
        Finset.sum_pos (fun s _ => neg_pos.mpr (h s))
          ⟨fun _ => true, Finset.mem_univ _⟩
      rw [Finset.sum_neg_distrib] at hpos
      linarith
    linarith
  have hs₂_ex : ∃ s₂ : Fin (n + 1) → Bool, (q (signVec s₂)).re ≤ 0 := by
    by_contra h
    push Not at h
    have hgt : 0 < ∑ s : Fin (n + 1) → Bool, (q (signVec s)).re :=
      Finset.sum_pos (fun s _ => h s) ⟨fun _ => true, Finset.mem_univ _⟩
    linarith
  obtain ⟨s₁, hs₁⟩ := hs₁_ex
  obtain ⟨s₂, hs₂⟩ := hs₂_ex
  let γ : ℝ → Fin (n + 1) → ℂ := fun t i =>
    signVec s₁ i *
      Complex.exp (if s₁ i = s₂ i then 0 else ((t * Real.pi : ℝ) : ℂ) * Complex.I)
  have hγ0 : γ 0 = signVec s₁ := by
    funext i
    by_cases h : s₁ i = s₂ i <;> simp [γ, h]
  have hγ1 : γ 1 = signVec s₂ := by
    funext i
    by_cases h : s₁ i = s₂ i
    · simp [γ, h, signVec]
    · simp only [γ, h, ↓reduceIte, one_mul, Complex.exp_pi_mul_I]
      cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp_all [signVec]
  have hγ_unit : ∀ t i, star (γ t i) * γ t i = 1 := by
    intro t i
    have hs1 : star (signVec s₁ i) * signVec s₁ i = 1 := by
      cases h : s₁ i <;> simp [signVec, h]
    have hexp :
        star (Complex.exp (if s₁ i = s₂ i then 0 else ((t * Real.pi : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (if s₁ i = s₂ i then 0 else ((t * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      by_cases h : s₁ i = s₂ i
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact (norm_eq_one_iff_star_mul_self _).mp (Complex.norm_exp_ofReal_mul_I (t * Real.pi))
    simp only [γ, star_mul']
    calc star (signVec s₁ i) *
            star (Complex.exp (if s₁ i = s₂ i then 0 else ((t * Real.pi : ℝ) : ℂ) * Complex.I)) *
            (signVec s₁ i *
              Complex.exp (if s₁ i = s₂ i then 0 else ((t * Real.pi : ℝ) : ℂ) * Complex.I))
        = (star (signVec s₁ i) * signVec s₁ i) *
            (star (Complex.exp (if s₁ i = s₂ i then 0 else ((t * Real.pi : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (if s₁ i = s₂ i then 0 else ((t * Real.pi : ℝ) : ℂ) * Complex.I)) := by
            ring
      _ = 1 := by rw [hs1, hexp, mul_one]
  let g : ℝ → ℝ := fun t => (q (γ t)).re
  have hg_cont : Continuous g := by
    have hγ_cont : ∀ i : Fin (n + 1), Continuous (fun t : ℝ => γ t i) := by
      intro i
      by_cases h : s₁ i = s₂ i
      · simp only [γ, h, ↓reduceIte]
        exact continuous_const
      · simp only [γ, h, ↓reduceIte]
        exact continuous_const.mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
              continuous_const))
    have hq_cont : Continuous (fun t : ℝ => q (γ t)) := by
      simp only [q, dotProduct, Pi.star_apply, Matrix.mulVec]
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      refine (continuous_star.comp (hγ_cont i)).mul ?_
      exact continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul (hγ_cont j)
    exact Complex.continuous_re.comp hq_cont
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := by
    refine ⟨?_, ?_⟩
    · simpa [g, hγ1] using hs₂
    · simpa [g, hγ0] using hs₁
  obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc' h01 hg_cont.continuousOn h0_mem
  have hqt₀ : q (γ t₀) = 0 :=
    eq_zero_of_star_eq_self_of_re_eq_zero (hermitian_quadForm_star_eq_self hK_herm (γ t₀)) ht₀
  let s : ℝ := Real.sqrt (n + 1 : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hstar_s : star ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hss : (s : ℂ) * (s : ℂ) = ((n + 1 : ℕ) : ℂ) := by
    have hreal : s * s = (n + 1 : ℝ) := Real.mul_self_sqrt (by positivity)
    exact_mod_cast hreal
  let y : Fin (n + 1) → ℂ := ((s : ℂ)⁻¹) • γ t₀
  have hy_norm : ∑ i : Fin (n + 1), star (y i) * y i = 1 := by
    calc ∑ i : Fin (n + 1), star (y i) * y i
        = ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) * ∑ i : Fin (n + 1), star (γ t₀ i) * γ t₀ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [y, Pi.smul_apply, smul_eq_mul, star_mul', hstar_s]; ring
      _ = ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) * ((n + 1 : ℕ) : ℂ) := by
            congr 1
            simp_rw [hγ_unit]
            simp
      _ = 1 := by
            rw [← hss]
            field_simp [hs_ne]
  have hy_diag : dotProduct (star y) ((Matrix.diagonal μ).mulVec y) = 0 := by
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.diagonal_apply]
    calc ∑ i, star (y i) * ∑ j, (if i = j then μ i else 0) * y j
        = ∑ i, μ i * (star (y i) * y i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            ring
      _ = ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) * ∑ i, μ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : star (y i) * y i = (s : ℂ)⁻¹ * (s : ℂ)⁻¹ := by
              simp only [y, Pi.smul_apply, smul_eq_mul, star_mul', hstar_s]
              calc (s : ℂ)⁻¹ * star (γ t₀ i) * ((s : ℂ)⁻¹ * γ t₀ i)
                  = (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * (star (γ t₀ i) * γ t₀ i) := by ring
                _ = (s : ℂ)⁻¹ * (s : ℂ)⁻¹ := by rw [hγ_unit, mul_one]
            rw [h1]; ring
      _ = 0 := by rw [hμ_sum, mul_zero]
  have hy_K : dotProduct (star y) (K.mulVec y) = 0 := by
    calc dotProduct (star y) (K.mulVec y)
        = ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) * q (γ t₀) := by
            simp only [y, q, dotProduct, Pi.star_apply, Matrix.mulVec, Pi.smul_apply,
              smul_eq_mul, star_mul', hstar_s]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hqt₀, mul_zero]
  let v : Fin (n + 1) → ℂ := U₀.mulVec y
  refine ⟨v, ?_, ?_⟩
  · change dotProduct (star (U₀.mulVec y)) (U₀.mulVec y) = 1
    rw [dotProduct_star_mulVec_left, Matrix.mulVec_mulVec, hU₀.2, Matrix.one_mulVec]
    exact hy_norm
  · rw [dotProduct_star_mulVec_conj]
    have hconjX : U₀ᴴ * X * U₀ = Matrix.diagonal μ + Complex.I • K := by
      calc U₀ᴴ * X * U₀ = U₀ᴴ * (H₁ + Complex.I • H₂) * U₀ := by rw [hX_split]
        _ = U₀ᴴ * H₁ * U₀ + Complex.I • (U₀ᴴ * H₂ * U₀) := by
              simp [Matrix.mul_add, Matrix.add_mul]
        _ = Matrix.diagonal μ + Complex.I • K := by rw [hU₀_diag]
    rw [hconjX, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      hy_diag, hy_K, smul_zero, add_zero]

/-- Every traceless complex `n × n` matrix is unitarily similar to a matrix whose diagonal
entries all vanish. -/
theorem exists_unitary_zero_diag_of_trace_zero {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) (htr : X.trace = 0) :
    ∃ W : Matrix (Fin n) (Fin n) ℂ,
      IsUnitary W ∧ ∀ k : Fin n, (Wᴴ * X * W) k k = 0 := by
  induction n with
  | zero =>
      exact ⟨1, isUnitary_one_local, fun k => Fin.elim0 k⟩
  | succ m ih =>
      obtain ⟨v, hv, hXv⟩ := exists_unit_isotropic_vec X htr
      obtain ⟨V, hV, hV0⟩ := exists_unitary_first_col v hv
      let Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Vᴴ * X * V
      have hY00 : Y 0 0 = 0 := by
        have hcalc : Y 0 0 = dotProduct (star v) (X.mulVec v) := by
          simp only [Y, Matrix.mul_apply, Matrix.conjTranspose_apply, hV0, dotProduct,
            Pi.star_apply, Matrix.mulVec]
          calc ∑ j, (∑ i, star (v i) * X i j) * v j
              = ∑ j, ∑ i, star (v i) * (X i j * v j) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ i, ∑ j, star (v i) * (X i j * v j) := Finset.sum_comm
            _ = ∑ i, star (v i) * ∑ j, X i j * v j := by
                  refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
        rw [hcalc, hXv]
      let X' : Matrix (Fin m) (Fin m) ℂ := Y.submatrix Fin.succ Fin.succ
      have hX'_tr : X'.trace = 0 := by
        have hY_tr : Y.trace = 0 := by rw [trace_conj_of_isUnitary hV, htr]
        have hsplit : Y.trace = Y 0 0 + X'.trace := by
          simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, X']
        rw [hY00, zero_add] at hsplit
        exact hsplit.symm.trans hY_tr
      obtain ⟨W', hW', hW'_diag⟩ := ih X' hX'_tr
      refine ⟨V * blockDiagOne 1 W', isUnitary_mul_local hV (isUnitary_blockDiagOne hW'), ?_⟩
      intro k
      have hassoc :
          (V * blockDiagOne 1 W')ᴴ * X * (V * blockDiagOne 1 W') =
            (blockDiagOne 1 W')ᴴ * Y * blockDiagOne 1 W' := by
        simp [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hassoc]
      refine Fin.cases ?_ ?_ k
      · rw [conj_blockDiagOne_diag_zero, hY00]
      · intro k'
        rw [conj_blockDiagOne_diag_succ]
        exact hW'_diag k'

/-! ### Section 5: Theorems 3 & 4 — Unitary and Simultaneous Unitary Diagonalization -/

/-- Any two commuting unitary matrices in `M_d(ℂ)` are simultaneously unitarily diagonalizable,
with unit-modulus eigenvalues. -/
theorem exists_unitary_simul_diag_two {d : ℕ}
    (U V : Matrix (Fin d) (Fin d) ℂ) (hU : IsUnitary U) (hV : IsUnitary V)
    (hcomm : U * V = V * U) :
    ∃ (W : Matrix (Fin d) (Fin d) ℂ) (μ ν : Fin d → ℂ),
      IsUnitary W ∧ (∀ i, ‖μ i‖ = 1) ∧ (∀ i, ‖ν i‖ = 1) ∧
      Wᴴ * U * W = Matrix.diagonal μ ∧ Wᴴ * V * W = Matrix.diagonal ν := by
  induction d with
  | zero =>
      refine ⟨1, Fin.elim0, Fin.elim0, isUnitary_one_local,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_⟩
      · ext i; exact Fin.elim0 i
      · ext i; exact Fin.elim0 i
  | succ n ih =>
      obtain ⟨v, μ₀, ν₀, hv, hUv, hVv⟩ := exists_common_unit_eigenvector U V hcomm
      obtain ⟨hμ₀_norm, hUhv⟩ := unitary_eigenvalue_norm_and_adj hU hv hUv
      obtain ⟨hν₀_norm, hVhv⟩ := unitary_eigenvalue_norm_and_adj hV hv hVv
      obtain ⟨Q, hQ, hQ0⟩ := exists_unitary_first_col v hv
      have hU_block : Qᴴ * U * Q = blockDiagOne μ₀ ((Qᴴ * U * Q).submatrix Fin.succ Fin.succ) :=
        conj_blockDiag_of_eigenvector U Q v μ₀ hQ hQ0 hUv hUhv
      have hV_block : Qᴴ * V * Q = blockDiagOne ν₀ ((Qᴴ * V * Q).submatrix Fin.succ Fin.succ) :=
        conj_blockDiag_of_eigenvector V Q v ν₀ hQ hQ0 hVv hVhv
      let U' : Matrix (Fin n) (Fin n) ℂ := (Qᴴ * U * Q).submatrix Fin.succ Fin.succ
      let V' : Matrix (Fin n) (Fin n) ℂ := (Qᴴ * V * Q).submatrix Fin.succ Fin.succ
      have hU'_unit : IsUnitary U' :=
        isUnitary_of_blockDiagOne (hU_block ▸ isUnitary_conj_local hQ hU)
      have hV'_unit : IsUnitary V' :=
        isUnitary_of_blockDiagOne (hV_block ▸ isUnitary_conj_local hQ hV)
      have hQUV_comm : (Qᴴ * U * Q) * (Qᴴ * V * Q) = (Qᴴ * V * Q) * (Qᴴ * U * Q) := by
        calc (Qᴴ * U * Q) * (Qᴴ * V * Q)
            = Qᴴ * U * (Q * Qᴴ) * V * Q := by simp [Matrix.mul_assoc]
          _ = Qᴴ * (U * V) * Q := by rw [hQ.1, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = Qᴴ * (V * U) * Q := by rw [hcomm]
          _ = Qᴴ * V * (Q * Qᴴ) * U * Q := by rw [hQ.1, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = (Qᴴ * V * Q) * (Qᴴ * U * Q) := by simp [Matrix.mul_assoc]
      have hcomm' : U' * V' = V' * U' :=
        comm_of_blockDiagOne (by rwa [← hU_block, ← hV_block])
      obtain ⟨W', μ', ν', hW', hμ', hν', hU_diag', hV_diag'⟩ := ih U' V' hU'_unit hV'_unit hcomm'
      refine ⟨Q * blockDiagOne 1 W', Fin.cons μ₀ μ', Fin.cons ν₀ ν',
        isUnitary_mul_local hQ (isUnitary_blockDiagOne hW'),
        Fin.cases hμ₀_norm hμ', Fin.cases hν₀_norm hν', ?_, ?_⟩
      · calc (Q * blockDiagOne 1 W')ᴴ * U * (Q * blockDiagOne 1 W')
            = (blockDiagOne 1 W')ᴴ * (Qᴴ * U * Q) * blockDiagOne 1 W' := by
                simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = blockDiagOne 1 W'ᴴ * blockDiagOne μ₀ U' * blockDiagOne 1 W' := by
                rw [hU_block, blockDiagOne_conjTranspose, star_one]
          _ = blockDiagOne μ₀ (W'ᴴ * U' * W') := by
                simp only [blockDiagOne_mul, one_mul, mul_one]
          _ = Matrix.diagonal (Fin.cons μ₀ μ') := by
                rw [hU_diag', blockDiagOne_diagonal]
      · calc (Q * blockDiagOne 1 W')ᴴ * V * (Q * blockDiagOne 1 W')
            = (blockDiagOne 1 W')ᴴ * (Qᴴ * V * Q) * blockDiagOne 1 W' := by
                simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = blockDiagOne 1 W'ᴴ * blockDiagOne ν₀ V' * blockDiagOne 1 W' := by
                rw [hV_block, blockDiagOne_conjTranspose, star_one]
          _ = blockDiagOne ν₀ (W'ᴴ * V' * W') := by
                simp only [blockDiagOne_mul, one_mul, mul_one]
          _ = Matrix.diagonal (Fin.cons ν₀ ν') := by
                rw [hV_diag', blockDiagOne_diagonal]

/-- Every unitary matrix in `M_d(ℂ)` is unitarily diagonalizable with unit-modulus eigenvalues. -/
theorem exists_unitary_diag_of_isUnitary {d : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : IsUnitary U) :
    ∃ (W : Matrix (Fin d) (Fin d) ℂ) (μ : Fin d → ℂ),
      IsUnitary W ∧ (∀ i, ‖μ i‖ = 1) ∧ Wᴴ * U * W = Matrix.diagonal μ := by
  obtain ⟨W, μ, _, hW, hμ, _, hdiag, _⟩ :=
    exists_unitary_simul_diag_two U 1 hU isUnitary_one_local (by simp)
  exact ⟨W, μ, hW, hμ, hdiag⟩

/-! ### Section 6: Eigenprojection Decomposition of a Unitary Matrix -/

/-- The orthogonal eigenprojection onto the `α`-eigenspace associated to a unitary
diagonalization `Wᴴ * U * W = Matrix.diagonal μ`. -/
noncomputable def unitaryEigenproj {d : ℕ}
    (W : Matrix (Fin d) (Fin d) ℂ) (μ : Fin d → ℂ) (α : ℂ) :
    Matrix (Fin d) (Fin d) ℂ := by
  classical
  exact W * Matrix.diagonal (fun i => if μ i = α then (1 : ℂ) else 0) * Wᴴ

private lemma eq_conj_diagonal_of_diag {d : ℕ}
    {U W : Matrix (Fin d) (Fin d) ℂ} {μ : Fin d → ℂ}
    (hW : IsUnitary W) (hdiag : Wᴴ * U * W = Matrix.diagonal μ) :
    U = W * Matrix.diagonal μ * Wᴴ := by
  calc U = (W * Wᴴ) * U * (W * Wᴴ) := by rw [hW.1, Matrix.one_mul, Matrix.mul_one]
    _ = W * (Wᴴ * U * W) * Wᴴ := by simp [Matrix.mul_assoc]
    _ = W * Matrix.diagonal μ * Wᴴ := by rw [hdiag]

private lemma conjTranspose_diagonal_local {d : ℕ} (f : Fin d → ℂ) :
    (Matrix.diagonal f)ᴴ = Matrix.diagonal (fun i => star (f i)) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

lemma unitaryEigenproj_conjTranspose {d : ℕ}
    (W : Matrix (Fin d) (Fin d) ℂ) (μ : Fin d → ℂ) (α : ℂ) :
    (unitaryEigenproj W μ α)ᴴ = unitaryEigenproj W μ α := by
  classical
  simp only [unitaryEigenproj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_diagonal_local, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hμ : μ i = α <;> simp [hμ]
  · simp [hij]

lemma unitaryEigenproj_mul_self {d : ℕ}
    {W : Matrix (Fin d) (Fin d) ℂ} (hW : IsUnitary W) (μ : Fin d → ℂ) (α : ℂ) :
    unitaryEigenproj W μ α * unitaryEigenproj W μ α = unitaryEigenproj W μ α := by
  classical
  calc unitaryEigenproj W μ α * unitaryEigenproj W μ α
      = W * Matrix.diagonal (fun i => if μ i = α then (1 : ℂ) else 0) * (Wᴴ * W) *
          Matrix.diagonal (fun i => if μ i = α then (1 : ℂ) else 0) * Wᴴ := by
          simp [unitaryEigenproj, Matrix.mul_assoc]
    _ = W * (Matrix.diagonal (fun i => if μ i = α then (1 : ℂ) else 0) *
          Matrix.diagonal (fun i => if μ i = α then (1 : ℂ) else 0)) * Wᴴ := by
          rw [hW.2, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = unitaryEigenproj W μ α := by
          simp only [unitaryEigenproj, Matrix.diagonal_mul_diagonal]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            by_cases hμ : μ i = α <;> simp [hμ]
          · simp [hij]

lemma unitaryEigenproj_mul_of_ne {d : ℕ}
    {W : Matrix (Fin d) (Fin d) ℂ} (hW : IsUnitary W) (μ : Fin d → ℂ) {α β : ℂ} (h : α ≠ β) :
    unitaryEigenproj W μ α * unitaryEigenproj W μ β = 0 := by
  classical
  calc unitaryEigenproj W μ α * unitaryEigenproj W μ β
      = W * Matrix.diagonal (fun i => if μ i = α then (1 : ℂ) else 0) * (Wᴴ * W) *
          Matrix.diagonal (fun i => if μ i = β then (1 : ℂ) else 0) * Wᴴ := by
          simp [unitaryEigenproj, Matrix.mul_assoc]
    _ = W * Matrix.diagonal (fun i =>
          (if μ i = α then (1 : ℂ) else 0) * (if μ i = β then (1 : ℂ) else 0)) * Wᴴ := by
          rw [hW.2, Matrix.mul_one]
          simp [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    _ = 0 := by
          have hzero : (fun i : Fin d =>
              (if μ i = α then (1 : ℂ) else 0) * (if μ i = β then (1 : ℂ) else 0)) =
              fun _ => 0 := by
            funext i
            by_cases h1 : μ i = α
            · simp [h1, h]
            · simp [h1]
          rw [hzero, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]

lemma mul_unitaryEigenproj {d : ℕ}
    {U W : Matrix (Fin d) (Fin d) ℂ} {μ : Fin d → ℂ}
    (hW : IsUnitary W) (hdiag : Wᴴ * U * W = Matrix.diagonal μ) (α : ℂ) :
    U * unitaryEigenproj W μ α = α • unitaryEigenproj W μ α := by
  classical
  rw [eq_conj_diagonal_of_diag hW hdiag]
  calc (W * Matrix.diagonal μ * Wᴴ) * unitaryEigenproj W μ α
      = W * Matrix.diagonal μ * (Wᴴ * W) *
          Matrix.diagonal (fun i => if μ i = α then (1 : ℂ) else 0) * Wᴴ := by
          simp [unitaryEigenproj, Matrix.mul_assoc]
    _ = W * Matrix.diagonal (fun i => μ i * (if μ i = α then (1 : ℂ) else 0)) * Wᴴ := by
          rw [hW.2, Matrix.mul_one]
          simp [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    _ = W * (α • Matrix.diagonal (fun i => if μ i = α then (1 : ℂ) else 0)) * Wᴴ := by
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            by_cases hμ : μ i = α <;> simp [hμ]
          · simp [hij]
    _ = α • unitaryEigenproj W μ α := by
          simp [unitaryEigenproj]

lemma unitaryEigenproj_mul {d : ℕ}
    {U W : Matrix (Fin d) (Fin d) ℂ} {μ : Fin d → ℂ}
    (hW : IsUnitary W) (hdiag : Wᴴ * U * W = Matrix.diagonal μ) (α : ℂ) :
    unitaryEigenproj W μ α * U = α • unitaryEigenproj W μ α := by
  classical
  rw [eq_conj_diagonal_of_diag hW hdiag]
  calc unitaryEigenproj W μ α * (W * Matrix.diagonal μ * Wᴴ)
      = W * Matrix.diagonal (fun i => if μ i = α then (1 : ℂ) else 0) * (Wᴴ * W) *
          Matrix.diagonal μ * Wᴴ := by
          simp [unitaryEigenproj, Matrix.mul_assoc]
    _ = W * Matrix.diagonal (fun i => (if μ i = α then (1 : ℂ) else 0) * μ i) * Wᴴ := by
          rw [hW.2, Matrix.mul_one]
          simp [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    _ = W * (α • Matrix.diagonal (fun i => if μ i = α then (1 : ℂ) else 0)) * Wᴴ := by
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            by_cases hμ : μ i = α <;> simp [hμ]
          · simp [hij]
    _ = α • unitaryEigenproj W μ α := by
          simp [unitaryEigenproj]

lemma conjTranspose_mul_unitaryEigenproj {d : ℕ}
    {U W : Matrix (Fin d) (Fin d) ℂ} {μ : Fin d → ℂ}
    (hW : IsUnitary W) (hdiag : Wᴴ * U * W = Matrix.diagonal μ) (α : ℂ) :
    Uᴴ * unitaryEigenproj W μ α = star α • unitaryEigenproj W μ α := by
  have h := congrArg Matrix.conjTranspose (unitaryEigenproj_mul hW hdiag α)
  simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, unitaryEigenproj_conjTranspose] using h

lemma unitaryEigenproj_mul_conjTranspose {d : ℕ}
    {U W : Matrix (Fin d) (Fin d) ℂ} {μ : Fin d → ℂ}
    (hW : IsUnitary W) (hdiag : Wᴴ * U * W = Matrix.diagonal μ) (α : ℂ) :
    unitaryEigenproj W μ α * Uᴴ = star α • unitaryEigenproj W μ α := by
  have h := congrArg Matrix.conjTranspose (mul_unitaryEigenproj hW hdiag α)
  simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, unitaryEigenproj_conjTranspose] using h

lemma sum_unitaryEigenproj {d : ℕ} [DecidableEq ℂ]
    {W : Matrix (Fin d) (Fin d) ℂ} (hW : IsUnitary W) (μ : Fin d → ℂ) :
    ∑ α ∈ Finset.univ.image μ, unitaryEigenproj W μ α = 1 := by
  have hEq : ∀ α : ℂ, unitaryEigenproj W μ α =
      W * Matrix.diagonal (fun i : Fin d => if μ i = α then (1 : ℂ) else 0) * Wᴴ := by
    intro α
    simp only [unitaryEigenproj]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hμ : μ i = α <;> simp [hμ]
    · simp [hij]
  have hsum_diag :
      ∑ α ∈ Finset.univ.image μ,
        Matrix.diagonal (fun i : Fin d => if μ i = α then (1 : ℂ) else 0) = 1 := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hmem : μ i ∈ Finset.univ.image μ := Finset.mem_image_of_mem μ (Finset.mem_univ i)
      simp [hmem]
    · simp [hij]
  calc ∑ α ∈ Finset.univ.image μ, unitaryEigenproj W μ α
      = ∑ α ∈ Finset.univ.image μ,
          W * Matrix.diagonal (fun i : Fin d => if μ i = α then (1 : ℂ) else 0) * Wᴴ := by
          refine Finset.sum_congr rfl fun α _ => hEq α
    _ = W * (∑ α ∈ Finset.univ.image μ,
          Matrix.diagonal (fun i : Fin d => if μ i = α then (1 : ℂ) else 0)) * Wᴴ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
    _ = W * 1 * Wᴴ := by rw [hsum_diag]
    _ = 1 := by rw [Matrix.mul_one, hW.1]

lemma eq_sum_smul_unitaryEigenproj {d : ℕ} [DecidableEq ℂ]
    {U W : Matrix (Fin d) (Fin d) ℂ} {μ : Fin d → ℂ}
    (hW : IsUnitary W) (hdiag : Wᴴ * U * W = Matrix.diagonal μ) :
    U = ∑ α ∈ Finset.univ.image μ, α • unitaryEigenproj W μ α := by
  have hEq : ∀ α : ℂ, unitaryEigenproj W μ α =
      W * Matrix.diagonal (fun i : Fin d => if μ i = α then (1 : ℂ) else 0) * Wᴴ := by
    intro α
    simp only [unitaryEigenproj]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hμ : μ i = α <;> simp [hμ]
    · simp [hij]
  have hsum_diag :
      ∑ α ∈ Finset.univ.image μ,
        α • Matrix.diagonal (fun i : Fin d => if μ i = α then (1 : ℂ) else 0) =
        Matrix.diagonal μ := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
      have hmem : μ i ∈ Finset.univ.image μ := Finset.mem_image_of_mem μ (Finset.mem_univ i)
      simp [hmem]
    · simp [hij]
  calc U = W * Matrix.diagonal μ * Wᴴ := eq_conj_diagonal_of_diag hW hdiag
    _ = W * (∑ α ∈ Finset.univ.image μ,
          α • Matrix.diagonal (fun i : Fin d => if μ i = α then (1 : ℂ) else 0)) * Wᴴ := by
          rw [hsum_diag]
    _ = ∑ α ∈ Finset.univ.image μ,
          α • (W * Matrix.diagonal (fun i : Fin d => if μ i = α then (1 : ℂ) else 0) * Wᴴ) := by
          simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = ∑ α ∈ Finset.univ.image μ, α • unitaryEigenproj W μ α := by
          refine Finset.sum_congr rfl fun α _ => by rw [hEq α]

/-- Spectral eigenprojection decomposition of any unitary matrix `U ∈ M_d(ℂ)`. -/
theorem exists_unitary_eigenproj_decomp {d : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : IsUnitary U) :
    ∃ (S : Finset ℂ) (P : ℂ → Matrix (Fin d) (Fin d) ℂ),
      (∀ α ∈ S, ‖α‖ = 1) ∧
      (∀ α, (P α)ᴴ = P α) ∧
      (∀ α, P α * P α = P α) ∧
      (∀ α β, α ≠ β → P α * P β = 0) ∧
      (∀ α, U * P α = α • P α) ∧
      (∀ α, P α * U = α • P α) ∧
      (∀ α, Uᴴ * P α = star α • P α) ∧
      (∀ α, P α * Uᴴ = star α • P α) ∧
      (∑ α ∈ S, P α = 1) ∧
      (U = ∑ α ∈ S, α • P α) := by
  classical
  obtain ⟨W, μ, hW, hμ, hdiag⟩ := exists_unitary_diag_of_isUnitary U hU
  refine ⟨Finset.univ.image μ, unitaryEigenproj W μ, ?_,
    unitaryEigenproj_conjTranspose W μ,
    unitaryEigenproj_mul_self hW μ,
    fun α β h => unitaryEigenproj_mul_of_ne hW μ h,
    mul_unitaryEigenproj hW hdiag,
    unitaryEigenproj_mul hW hdiag,
    conjTranspose_mul_unitaryEigenproj hW hdiag,
    unitaryEigenproj_mul_conjTranspose hW hdiag,
    sum_unitaryEigenproj hW μ,
    eq_sum_smul_unitaryEigenproj hW hdiag⟩
  intro α hα
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hα
  exact hμ i

end MaximumMixedUnitaryRankChoiThree
