/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import MaximumMixedUnitaryRankChoiThree.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Sharp Lower-Bound Witness at Choi Rank Three (`d = 6`, Mixed-Unitary Rank `5`)

Proves `choi_rank_three_witness_rank_five` unconditionally in pure-kernel Lean 4:
there exists a mixed-unitary channel `Φ` on `M_6(ℂ)` of Choi rank `3` whose exact
mixed-unitary rank is `5`.

The witness is the `6 × 6` Schur channel `Φ(X) = B ∘ X` built from the `p = 3`
mutually unbiased basis (MUB) correlation matrix `B` with rational weights
`(1, 2, 2, 1, 2, 2) / 10`.
-/

@[expose] public section

namespace MaximumMixedUnitaryRankChoiThree

open scoped BigOperators Matrix
open Finset

/-! ### Section 1: Elementary complex norm, conjugation, and `ζ_3` helpers -/

private lemma mul_star_self_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, mul_star_self_eq_normSq]

private lemma mul_star_re (z : ℂ) : (z * star z).re = Complex.normSq z := by
  rw [mul_star_self_eq_normSq, Complex.ofReal_re]

private lemma mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_star_self_eq_normSq, Complex.normSq_eq_norm_sq, hz]
  norm_num

private lemma star_mul_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, mul_star_eq_one_of_norm_eq_one hz]

private lemma norm_eq_one_of_mul_star_eq_one {z : ℂ} (hz : z * star z = 1) : ‖z‖ = 1 := by
  have h1 : Complex.normSq z = 1 := by
    rw [← mul_star_re, hz, Complex.one_re]
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg z]

private lemma star_ofReal_C (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma inv_sqrt3_mul_inv_sqrt3 :
    ((Real.sqrt 3 : ℂ))⁻¹ * ((Real.sqrt 3 : ℂ))⁻¹ = (3 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- Primitive cube root of unity `ζ_3 = exp(2πi / 3)`. -/
private noncomputable def zeta3 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma zeta3_eq_exp :
    zeta3 = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  unfold zeta3
  congr 1
  push_cast
  ring

private lemma zeta3_norm : ‖zeta3‖ = 1 := by
  rw [zeta3_eq_exp]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma zeta3_pow_three : zeta3 ^ 3 = 1 := by
  rw [zeta3_eq_exp, ← Complex.exp_nat_mul]
  have harg : (3 : ℕ) * (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.exp_two_pi_mul_I

private lemma zeta3_pow_mod3 (n : ℕ) : zeta3 ^ n = zeta3 ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, zeta3_pow_three, one_pow, one_mul]

private lemma zeta3_ne_zero : zeta3 ≠ 0 := by
  unfold zeta3
  exact Complex.exp_ne_zero _

private lemma star_zeta3 : star zeta3 = zeta3 ^ 2 := by
  apply mul_left_cancel₀ zeta3_ne_zero
  rw [mul_star_eq_one_of_norm_eq_one zeta3_norm]
  calc
    (1 : ℂ) = zeta3 ^ 3 := zeta3_pow_three.symm
    _ = zeta3 * zeta3 ^ 2 := by ring

private lemma star_zeta3_sq : star (zeta3 ^ 2) = zeta3 := by
  rw [star_pow, star_zeta3]
  calc
    (zeta3 ^ 2) ^ 2 = zeta3 ^ 3 * zeta3 := by ring
    _ = zeta3 := by rw [zeta3_pow_three, one_mul]

private lemma zeta3_im_pos : 0 < zeta3.im := by
  rw [zeta3_eq_exp, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma zeta3_ne_one : zeta3 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.one_im] at him
  linarith [zeta3_im_pos]

private lemma zeta3_sum_zero : 1 + zeta3 + zeta3 ^ 2 = 0 := by
  have hfac : (zeta3 - 1) * (1 + zeta3 + zeta3 ^ 2) = 0 := by
    calc
      (zeta3 - 1) * (1 + zeta3 + zeta3 ^ 2) = zeta3 ^ 3 - 1 := by ring
      _ = 0 := by rw [zeta3_pow_three, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr zeta3_ne_one)

private lemma zeta3_re : zeta3.re = -(1 / 2 : ℝ) := by
  have hre := congrArg Complex.re zeta3_sum_zero
  have hsq : (zeta3 ^ 2).re = zeta3.re := by
    rw [← star_zeta3]
    simp
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re, hsq] at hre
  linarith

private lemma real_lincomb_zeta3_eq_zero {a b c : ℝ}
    (h : (a : ℂ) + (b : ℂ) * zeta3 + (c : ℂ) * zeta3 ^ 2 = 0) :
    a = b ∧ b = c := by
  have him := congrArg Complex.im h
  have hsq_im : (zeta3 ^ 2).im = -zeta3.im := by
    rw [← star_zeta3]
    simp
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    zero_mul, add_zero, zero_add, Complex.zero_im, hsq_im] at him
  have hbc : b = c := by nlinarith [zeta3_im_pos]
  have hre := congrArg Complex.re h
  have hsq_re : (zeta3 ^ 2).re = -(1 / 2 : ℝ) := by
    rw [← star_zeta3]
    simp [zeta3_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re, zeta3_re, hsq_re] at hre
  exact ⟨by linarith, hbc⟩

/-! ### Section 2: Entrywise Schur product and Choi-rank equality -/

/-- Entrywise (Hadamard / Schur) product of two `n × n` complex matrices. -/
private def hadamard {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => A i j * B i j

private lemma choiMatrix_hadamard_apply {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)
    (p q : Fin d × Fin d) :
    choiMatrix (hadamard B) p q = if p.1 = p.2 ∧ q.1 = q.2 then B p.1 q.1 else 0 := by
  simp only [choiMatrix, hadamard, Matrix.of_apply, Matrix.single_apply]
  by_cases h : p.1 = p.2 ∧ q.1 = q.2
  · rcases h with ⟨h1, h2⟩
    simp [h1, h2]
  · simp only [h, ↓reduceIte]
    have h' : ¬ (p.2 = p.1 ∧ q.2 = q.1) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
    simp [h']

private lemma finrank_map_of_injective
    {R V W : Type*} [DivisionRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W) (hf : Function.Injective f) (S : Submodule R V) :
    Module.finrank R (S.map f) = Module.finrank R S := by
  have hrange : S.map f = LinearMap.range (f.comp S.subtype) := by
    ext x
    simp [Submodule.mem_map, LinearMap.mem_range]
  rw [hrange]
  exact LinearMap.finrank_range_of_inj (hf.comp Subtype.val_injective)

/-- For every `d × d` matrix `B`, the Choi rank of the Schur map `X ↦ hadamard B X`
equals the matrix rank of `B`. -/
private lemma choiRank_hadamard {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) :
    choiRank (hadamard B) = B.rank := by
  let diagEmbed : (Fin d → ℂ) →ₗ[ℂ] (Fin d × Fin d → ℂ) :=
    { toFun := fun v p => if p.1 = p.2 then v p.1 else 0
      map_add' := fun u v => by
        ext p
        simp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun r v => by
        ext p
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  let diagProj : (Fin d × Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun w i => w (i, i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hleft_inv : ∀ v : Fin d → ℂ, diagProj (diagEmbed v) = v := by
    intro v
    ext i
    simp [diagProj, diagEmbed]
  have hinj : Function.Injective diagEmbed := by
    intro u v huv
    simpa [hleft_inv] using congrArg diagProj huv
  have hcomp :
      (choiMatrix (hadamard B)).mulVecLin =
        diagEmbed.comp (B.mulVecLin.comp diagProj) := by
    apply LinearMap.ext
    intro w
    funext p
    simp only [LinearMap.comp_apply, diagEmbed, diagProj, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, choiMatrix_hadamard_apply]
    by_cases hp : p.1 = p.2
    · simp only [hp, ↓reduceIte, true_and]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        simp [hlk.symm]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · simp only [hp, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero]
  have hrange :
      LinearMap.range (choiMatrix (hadamard B)).mulVecLin =
        (LinearMap.range B.mulVecLin).map diagEmbed := by
    rw [hcomp, LinearMap.range_comp, LinearMap.range_comp]
    have hsurj : LinearMap.range diagProj = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro v
      exact ⟨diagEmbed v, hleft_inv v⟩
    rw [hsurj, Submodule.map_top]
  rw [choiRank, Matrix.rank, Matrix.rank, hrange]
  exact finrank_map_of_injective diagEmbed hinj (LinearMap.range B.mulVecLin)

/-! ### Section 3: Schur mixed-unitary decompositions ↔ toroidal decompositions -/

private def HasToroidalDecomp {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (N : ℕ) : Prop :=
  ∃ (w : Fin N → ℝ) (x : Fin N → Fin n → ℂ),
    (∀ a, 0 < w a) ∧
    (∑ a : Fin N, w a = 1) ∧
    (∀ a i, ‖x a i‖ = 1) ∧
    B = ∑ a : Fin N, (w a : ℂ) • Matrix.vecMulVec (x a) (star (x a))

private lemma diagonal_unit_mul {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (k i j : Fin n) :
    (U * Matrix.of (fun r s : Fin n => if r = k ∧ s = k then (1 : ℂ) else 0) * Uᴴ) i j =
      U i k * star (U j k) := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
  have hinner : ∀ x : Fin n,
      ∑ r : Fin n, U i r * (if r = k ∧ x = k then (1 : ℂ) else 0) =
        if x = k then U i k else 0 := by
    intro x
    by_cases hx : x = k
    · subst hx
      simp
    · simp [hx]
  simp_rw [hinner]
  simp

private lemma schur_mixed_unitary_to_toroidal
    {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB_diag : ∀ i, B i i = 1)
    (h : HasMixedUnitaryDecomp (hadamard B) N) :
    HasToroidalDecomp B N := by
  rcases h with ⟨w, U, hw_pos, hw_sum, hU, hEq⟩
  have hdiag : ∀ (a : Fin N) (i k : Fin n), i ≠ k → U a i k = 0 := by
    intro a i k hik
    let Ek : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun r s => if r = k ∧ s = k then (1 : ℂ) else 0
    have hBEk : hadamard B Ek = Ek := by
      ext r s
      simp only [hadamard, Matrix.of_apply, Ek]
      by_cases hrs : r = k ∧ s = k
      · rcases hrs with ⟨rfl, rfl⟩
        simp [hB_diag _]
      · simp [hrs]
    have hmat := hEq Ek
    rw [hBEk] at hmat
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i i).re) hmat
    have hlhs : (Ek i i).re = 0 := by
      simp [Ek, hik]
    rw [hlhs] at hentry
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Ek,
      diagonal_unit_mul] at hentry
    have hrhs :
        (∑ b : Fin N, (w b : ℂ) * (U b i k * star (U b i k))).re =
          ∑ b : Fin N, w b * Complex.normSq (U b i k) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_star_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hrhs] at hentry
    have hterm0 : w a * Complex.normSq (U a i k) = 0 := by
      have hnonneg : ∀ b ∈ (Finset.univ : Finset (Fin N)),
          0 ≤ w b * Complex.normSq (U b i k) := fun b _ =>
        mul_nonneg (le_of_lt (hw_pos b)) (Complex.normSq_nonneg _)
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hentry.symm a (Finset.mem_univ a)
    have hns : Complex.normSq (U a i k) = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (hw_pos a))
    exact Complex.normSq_eq_zero.mp hns
  refine ⟨w, fun a i => U a i i, hw_pos, hw_sum, ?_, ?_⟩
  · intro a i
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) (hU a).1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have hsum1 : ∑ k : Fin n, U a i k * star (U a i k) = U a i i * star (U a i i) := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki
        rw [hdiag a i k hki.symm, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum1] at h1
    exact norm_eq_one_of_mul_star_eq_one h1
  · let J : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ => 1
    have hBJ : hadamard B J = B := by
      ext i j
      simp [hadamard, J]
    have hmat := hEq J
    rw [hBJ] at hmat
    rw [hmat]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J, Matrix.of_apply, mul_one]
    have hleft : ∀ r : Fin n, (∑ s : Fin n, U a i s) * star (U a j r) =
        U a i i * star (U a j r) := by
      intro r
      congr 1
      rw [Finset.sum_eq_single i]
      · intro s _ hsi
        exact hdiag a i s hsi.symm
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp_rw [hleft]
    rw [Finset.sum_eq_single j]
    · intro r _ hrj
      rw [hdiag a j r hrj.symm, star_zero, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

private lemma toroidal_to_schur_mixed_unitary
    {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (h : HasToroidalDecomp B N) :
    HasMixedUnitaryDecomp (hadamard B) N := by
  rcases h with ⟨w, x, hw_pos, hw_sum, hx, hB_eq⟩
  refine ⟨w, fun a => Matrix.diagonal (x a), hw_pos, hw_sum, ?_, ?_⟩
  · intro a
    constructor
    · ext i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          exact mul_star_eq_one_of_norm_eq_one (hx a i)
        · intro k _ hki
          simp only [hki.symm, ↓reduceIte, zero_mul]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hik : i = k
        · subst hik
          simp only [Ne.symm hij, ↓reduceIte, star_zero, mul_zero]
        · simp only [hik, ↓reduceIte, zero_mul]
    · ext i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          exact star_mul_eq_one_of_norm_eq_one (hx a i)
        · intro k _ hki
          simp only [hki, ↓reduceIte, star_zero, zero_mul]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hik : i = k
        · subst hik
          simp only [hij, ↓reduceIte, mul_zero]
        · simp only [Ne.symm hik, ↓reduceIte, star_zero, zero_mul]
  · intro X
    ext i j
    rw [hB_eq]
    simp only [hadamard, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hdiagmul :
        (Matrix.diagonal (x a) * X * (Matrix.diagonal (x a))ᴴ) i j =
          x a i * X i j * star (x a j) := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
      have h1 : ∀ r : Fin n,
          (∑ s : Fin n, (if i = s then x a i else 0) * X s r) = x a i * X i r := by
        intro r
        rw [Finset.sum_eq_single i]
        · simp
        · intro s _ hsi
          simp [hsi.symm]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      simp_rw [h1]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
      · intro r _ hrj
        simp only [hrj.symm, ↓reduceIte, star_zero, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hdiagmul]
    ring

/-! ### Section 4: `p = 3` MUB frame, unimodularity, rank `3`, and 5-term witness -/

private noncomputable def mubVec3 (t : Fin 2) (j : Fin 3) : Fin 3 → ℂ :=
  fun z => zeta3 ^ ((t.val + 1) * z.val ^ 2 + j.val * z.val)

private noncomputable def qFrame3 : Matrix (Fin 3) (Fin 6) ℂ :=
  Matrix.of fun z m =>
    if m.val < 3 then
      if z.val = m.val then 1 else 0
    else
      ((Real.sqrt 3 : ℂ))⁻¹ * zeta3 ^ ((m.val - 3) * z.val)

private noncomputable def mubAtomVec3 (t : Fin 2) (j : Fin 3) : Fin 6 → ℂ :=
  qFrame3ᴴ.mulVec (mubVec3 t j)

private noncomputable def mubAtomMat3 (t : Fin 2) (j : Fin 3) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.vecMulVec (mubAtomVec3 t j) (star (mubAtomVec3 t j))

private noncomputable def witnessW3 : Fin 2 → Fin 3 → ℝ :=
  fun _ j => if j = 0 then (1 : ℝ) / 10 else (2 : ℝ) / 10

private noncomputable def witnessY3 : Matrix (Fin 3) (Fin 3) ℂ :=
  ∑ t : Fin 2, ∑ j : Fin 3,
    (witnessW3 t j : ℂ) • Matrix.vecMulVec (mubVec3 t j) (star (mubVec3 t j))

private noncomputable def witnessB3 : Matrix (Fin 6) (Fin 6) ℂ :=
  ∑ t : Fin 2, ∑ j : Fin 3, (witnessW3 t j : ℂ) • mubAtomMat3 t j

private lemma qFrame3_topLeft (z k : Fin 3) :
    qFrame3 z ⟨k.val, by omega⟩ = if z = k then 1 else 0 := by
  have hk : k.val < 3 := k.isLt
  simp only [qFrame3, Matrix.of_apply, hk, ↓reduceIte]
  by_cases hzk : z = k
  · subst hzk; simp
  · have hne : z.val ≠ k.val := fun h => hzk (Fin.ext h)
    simp [hzk, hne]

private lemma qFrame3_conj_topLeft (Y : Matrix (Fin 3) (Fin 3) ℂ) (a b : Fin 3) :
    (qFrame3ᴴ * Y * qFrame3) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = Y a b := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, qFrame3_topLeft]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro x _ hxb; simp [hxb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma qFrame3_conj_vecMulVec (c : Fin 3 → ℂ) :
    qFrame3ᴴ * Matrix.vecMulVec c (star c) * qFrame3 =
      Matrix.vecMulVec (qFrame3ᴴ.mulVec c) (star (qFrame3ᴴ.mulVec c)) := by
  ext m l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul, star_star]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => by ring

private lemma mubAtomMat3_eq_qFrame3_conj (t : Fin 2) (j : Fin 3) :
    mubAtomMat3 t j =
      qFrame3ᴴ * Matrix.vecMulVec (mubVec3 t j) (star (mubVec3 t j)) * qFrame3 := by
  rw [qFrame3_conj_vecMulVec]
  rfl

private lemma witnessB3_eq_qFrame3_conj :
    witnessB3 = qFrame3ᴴ * witnessY3 * qFrame3 := by
  unfold witnessB3 witnessY3
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mubAtomMat3_eq_qFrame3_conj]

private lemma qFrame3_mulVec_fst (c : Fin 3 → ℂ) (z : Fin 3) :
    qFrame3ᴴ.mulVec c ⟨z.val, by omega⟩ = c z := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, qFrame3_topLeft]
  rw [Finset.sum_eq_single z]
  · simp
  · intro w _ hwz; simp [hwz]
  · intro hz; exact absurd (Finset.mem_univ z) hz

private lemma mubAtomVec3_norm (t : Fin 2) (j : Fin 3) (m : Fin 6) :
    ‖mubAtomVec3 t j m‖ = 1 := by
  by_cases hm : m.val < 3
  · have hm_eq : m = ⟨m.val, by omega⟩ := rfl
    have hval : mubAtomVec3 t j m = mubVec3 t j ⟨m.val, hm⟩ := by
      simpa [mubAtomVec3] using qFrame3_mulVec_fst (mubVec3 t j) ⟨m.val, hm⟩
    rw [hval, mubVec3, norm_pow, zeta3_norm, one_pow]
  · apply norm_eq_one_of_mul_star_eq_one
    set k : ℕ := m.val - 3
    set v : ℂ := zeta3 ^ (t.val + 1)
    set u : ℂ := zeta3 ^ j.val * (zeta3 ^ 2) ^ k
    have hv3 : v ^ 3 = 1 := by
      dsimp [v]
      rw [← pow_mul, mul_comm, pow_mul, zeta3_pow_three, one_pow]
    have hv_star : star v = v ^ 2 := by
      change star (zeta3 ^ (t.val + 1)) = (zeta3 ^ (t.val + 1)) ^ 2
      rw [star_pow, star_zeta3, ← pow_mul, ← pow_mul, mul_comm]
    have hv_sum : 1 + v + v ^ 2 = 0 := by
      dsimp [v]
      fin_cases t
      · simpa using zeta3_sum_zero
      · have h4 : (zeta3 ^ 2) ^ 2 = zeta3 := by
          calc (zeta3 ^ 2) ^ 2 = zeta3 ^ 3 * zeta3 := by ring
          _ = zeta3 := by rw [zeta3_pow_three, one_mul]
        simpa [h4] using (by linear_combination zeta3_sum_zero : 1 + zeta3 ^ 2 + zeta3 = 0)
    have hu3 : u ^ 3 = 1 := by
      dsimp [u]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j.val 3, pow_mul,
        zeta3_pow_three, one_pow, one_mul]
      have h23 : 2 * (k * 3) = 3 * (2 * k) := by ring
      rw [h23, pow_mul, zeta3_pow_three, one_pow]
    have hu_star : star u = u ^ 2 := by
      change star (zeta3 ^ j.val * (zeta3 ^ 2) ^ k) = (zeta3 ^ j.val * (zeta3 ^ 2) ^ k) ^ 2
      simp only [star_mul, star_pow, star_zeta3]
      ring
    have hform : mubAtomVec3 t j m = ((Real.sqrt 3 : ℂ))⁻¹ * (1 + v * u + v * u ^ 2) := by
      simp only [mubAtomVec3, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, qFrame3, Matrix.of_apply, hm, ↓reduceIte, mubVec3, Fin.val_zero,
        Fin.val_one, Fin.val_two, star_mul, star_inv₀, star_ofReal_C, star_pow, star_zeta3]
      have h0 : (zeta3 ^ 2) ^ (k * 0) * ((Real.sqrt 3 : ℂ))⁻¹ *
          zeta3 ^ ((t.val + 1) * 0 ^ 2 + j.val * 0) = ((Real.sqrt 3 : ℂ))⁻¹ * 1 := by
        simp
      have h1 : (zeta3 ^ 2) ^ (k * 1) * ((Real.sqrt 3 : ℂ))⁻¹ *
          zeta3 ^ ((t.val + 1) * 1 ^ 2 + j.val * 1) = ((Real.sqrt 3 : ℂ))⁻¹ * (v * u) := by
        simp only [v, u, one_pow, mul_one, pow_add]
        ring
      have h2 : (zeta3 ^ 2) ^ (k * 2) * ((Real.sqrt 3 : ℂ))⁻¹ *
          zeta3 ^ ((t.val + 1) * 2 ^ 2 + j.val * 2) = ((Real.sqrt 3 : ℂ))⁻¹ * (v * u ^ 2) := by
        have h4 : zeta3 ^ ((t.val + 1) * 2 ^ 2 + j.val * 2) =
            zeta3 ^ (t.val + 1) * (zeta3 ^ j.val) ^ 2 := by
          have hexp : (t.val + 1) * 2 ^ 2 + j.val * 2 =
              3 * (t.val + 1) + ((t.val + 1) + j.val * 2) := by ring
          rw [hexp, pow_add, pow_mul, zeta3_pow_three, one_pow, one_mul, pow_add, pow_mul]
        rw [h4, pow_mul]
        dsimp [v, u]
        ring
      change ((zeta3 ^ 2) ^ (k * 0) * ((Real.sqrt 3 : ℂ))⁻¹ *
            zeta3 ^ ((t.val + 1) * 0 ^ 2 + j.val * 0)) +
          ((zeta3 ^ 2) ^ (k * 1) * ((Real.sqrt 3 : ℂ))⁻¹ *
            zeta3 ^ ((t.val + 1) * 1 ^ 2 + j.val * 1)) +
          ((zeta3 ^ 2) ^ (k * 2) * ((Real.sqrt 3 : ℂ))⁻¹ *
            zeta3 ^ ((t.val + 1) * 2 ^ 2 + j.val * 2)) = _
      rw [h0, h1, h2]
      ring
    have hstar_inner :
        star (1 + v * u + v * u ^ 2) = 1 + v ^ 2 * u ^ 2 + v ^ 2 * (u ^ 2) ^ 2 := by
      rw [star_add, star_add, star_one, star_mul v u, star_mul v (u ^ 2), star_pow u 2,
        hv_star, hu_star]
      ring
    rw [hform, star_mul, star_inv₀, star_ofReal_C, hstar_inner]
    have hsum3 : (1 + v * u + v * u ^ 2) * (1 + v ^ 2 * u ^ 2 + v ^ 2 * (u ^ 2) ^ 2) = 3 := by
      linear_combination
        (u + u ^ 2) * hv_sum +
        (u ^ 3 + u ^ 4 + u ^ 5 + u ^ 6) * hv3 +
        (2 + u + u ^ 2 + u ^ 3 + v ^ 2 * u) * hu3
    have hsq := inv_sqrt3_mul_inv_sqrt3
    calc
      ((Real.sqrt 3 : ℂ))⁻¹ * (1 + v * u + v * u ^ 2) *
          ((1 + v ^ 2 * u ^ 2 + v ^ 2 * (u ^ 2) ^ 2) * ((Real.sqrt 3 : ℂ))⁻¹)
          = (((Real.sqrt 3 : ℂ))⁻¹ * ((Real.sqrt 3 : ℂ))⁻¹) *
              ((1 + v * u + v * u ^ 2) * (1 + v ^ 2 * u ^ 2 + v ^ 2 * (u ^ 2) ^ 2)) := by ring
      _ = (3 : ℂ)⁻¹ * 3 := by rw [hsq, hsum3]
      _ = 1 := by norm_num

private lemma mubVec3_mul_star (t : Fin 2) (j : Fin 3) (a b : Fin 3) :
    mubVec3 t j a * star (mubVec3 t j b) =
      zeta3 ^ (((t.val + 1) * a.val ^ 2 + j.val * a.val +
        2 * ((t.val + 1) * b.val ^ 2 + j.val * b.val)) % 3) := by
  simp only [mubVec3, star_pow, star_zeta3, ← pow_mul, ← pow_add]
  exact zeta3_pow_mod3 _

private lemma sum_mubVec3_outer (t : Fin 2) :
    ∑ j : Fin 3, Matrix.vecMulVec (mubVec3 t j) (star (mubVec3 t j)) =
      (3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three, mubVec3_mul_star]
  fin_cases t <;> fin_cases a <;> fin_cases b <;> norm_num <;>
    try linear_combination zeta3_sum_zero

private lemma sum_mubAtomMat3_eq :
    ∑ j : Fin 3, mubAtomMat3 0 j = ∑ j : Fin 3, mubAtomMat3 1 j := by
  simp only [mubAtomMat3_eq_qFrame3_conj, ← Matrix.sum_mul, ← Matrix.mul_sum, sum_mubVec3_outer]

private lemma witnessB3_hasToroidal5 : HasToroidalDecomp witnessB3 5 := by
  let w5 : Fin 5 → ℝ := fun a => match a with
    | 0 => 1 / 10 | 1 => 1 / 10 | 2 => 2 / 10 | 3 => 3 / 10 | 4 => 3 / 10
  let x5 : Fin 5 → Fin 6 → ℂ := fun a => match a with
    | 0 => mubAtomVec3 0 1 | 1 => mubAtomVec3 0 2 | 2 => mubAtomVec3 1 0
    | 3 => mubAtomVec3 1 1 | 4 => mubAtomVec3 1 2
  refine ⟨w5, x5, ?_, ?_, ?_, ?_⟩
  · intro a
    fin_cases a <;> norm_num [w5]
  · simp [Fin.sum_univ_five, w5]
    norm_num
  · intro a m
    fin_cases a <;> exact mubAtomVec3_norm _ _ m
  · have hrel : mubAtomMat3 0 0 + mubAtomMat3 0 1 + mubAtomMat3 0 2 =
        mubAtomMat3 1 0 + mubAtomMat3 1 1 + mubAtomMat3 1 2 := by
      simpa [Fin.sum_univ_three] using sum_mubAtomMat3_eq
    ext i j
    have hrel_ij := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M i j) hrel
    simp only [Matrix.add_apply, mubAtomMat3] at hrel_ij
    simp only [witnessB3, witnessW3, w5, x5, Fin.sum_univ_two, Fin.sum_univ_three,
      Fin.sum_univ_five, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.reduceEq, ↓reduceIte, mubAtomMat3]
    push_cast
    linear_combination ((1 : ℂ) / 10) * hrel_ij

private lemma witnessB3_diag (i : Fin 6) : witnessB3 i i = 1 := by
  rcases witnessB3_hasToroidal5 with ⟨w, x, _, hw_sum, hx, hB_eq⟩
  rw [hB_eq]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply]
  have h1 : ∀ a : Fin 5, (w a : ℂ) * (x a i * star (x a i)) = (w a : ℂ) := by
    intro a
    rw [mul_star_eq_one_of_norm_eq_one (hx a i), mul_one]
  simp_rw [h1]
  rw [← Complex.ofReal_sum, hw_sum, Complex.ofReal_one]

private lemma witnessY3_mulVec_injective :
    Function.Injective witnessY3.mulVecLin := by
  have hker : LinearMap.ker witnessY3.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hq0 : (∑ a : Fin 3, ∑ b : Fin 3, star (v a) * witnessY3 a b * v b).re = 0 := by
      have hstep :
          ∑ a : Fin 3, ∑ b : Fin 3, star (v a) * witnessY3 a b * v b =
            ∑ a : Fin 3, star (v a) * witnessY3.mulVec v a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hstep, show witnessY3.mulVec v = 0 from hv]
      simp
    have hq_exp :
        (∑ a : Fin 3, ∑ b : Fin 3, star (v a) * witnessY3 a b * v b).re =
          ∑ t : Fin 2, ∑ j : Fin 3,
            witnessW3 t j * Complex.normSq (∑ b : Fin 3, star (mubVec3 t j b) * v b) := by
      have hC :
          ∑ a : Fin 3, ∑ b : Fin 3, star (v a) * witnessY3 a b * v b =
            ∑ t : Fin 2, ∑ j : Fin 3, (witnessW3 t j : ℂ) *
              (star (∑ b : Fin 3, star (mubVec3 t j b) * v b) *
                (∑ b : Fin 3, star (mubVec3 t j b) * v b)) := by
        simp only [witnessY3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.vecMulVec_apply, Pi.star_apply]
        calc
          ∑ a : Fin 3, ∑ b : Fin 3,
              star (v a) *
                (∑ t : Fin 2, ∑ j : Fin 3,
                  (witnessW3 t j : ℂ) * (mubVec3 t j a * star (mubVec3 t j b))) * v b
              = ∑ a : Fin 3, ∑ b : Fin 3, ∑ t : Fin 2, ∑ j : Fin 3,
                  (witnessW3 t j : ℂ) *
                    ((star (v a) * mubVec3 t j a) * (star (mubVec3 t j b) * v b)) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ t : Fin 2, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
                (witnessW3 t j : ℂ) *
                  ((star (v a) * mubVec3 t j a) * (star (mubVec3 t j b) * v b)) := by
                rw [Finset.sum_comm]
                calc
                  ∑ b : Fin 3, ∑ a : Fin 3, ∑ t : Fin 2, ∑ j : Fin 3,
                      (witnessW3 t j : ℂ) *
                        ((star (v a) * mubVec3 t j a) * (star (mubVec3 t j b) * v b))
                      = ∑ b : Fin 3, ∑ t : Fin 2, ∑ a : Fin 3, ∑ j : Fin 3, _ := by
                        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
                  _ = ∑ t : Fin 2, ∑ b : Fin 3, ∑ a : Fin 3, ∑ j : Fin 3, _ := Finset.sum_comm
                  _ = ∑ t : Fin 2, ∑ b : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, _ := by
                        refine Finset.sum_congr rfl fun t _ =>
                          Finset.sum_congr rfl fun b _ => Finset.sum_comm
                  _ = ∑ t : Fin 2, ∑ j : Fin 3, ∑ b : Fin 3, ∑ a : Fin 3, _ := by
                        refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
                  _ = ∑ t : Fin 2, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, _ := by
                        refine Finset.sum_congr rfl fun t _ =>
                          Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = _ := by
                refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
                have hpull :
                    ∑ a : Fin 3, ∑ b : Fin 3,
                        (witnessW3 t j : ℂ) *
                          ((star (v a) * mubVec3 t j a) * (star (mubVec3 t j b) * v b)) =
                      (witnessW3 t j : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3,
                        ((star (v a) * mubVec3 t j a) * (star (mubVec3 t j b) * v b)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
                rw [hpull]
                congr 1
                rw [star_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                simp only [star_mul, star_star]
      rw [hC, Complex.re_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hq_exp] at hq0
    have hw_pos : ∀ t j, 0 < witnessW3 t j := by
      intro t j
      unfold witnessW3
      split_ifs <;> norm_num
    have ht0_sum : ∑ j : Fin 3,
        witnessW3 0 j * Complex.normSq (∑ b : Fin 3, star (mubVec3 0 j b) * v b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (le_of_lt (hw_pos t j)) (Complex.normSq_nonneg _))).mp hq0 0
        (Finset.mem_univ 0)
    have hdot0 : ∀ j : Fin 3, ∑ b : Fin 3, star (mubVec3 0 j b) * v b = 0 := by
      intro j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
        mul_nonneg (le_of_lt (hw_pos 0 j')) (Complex.normSq_nonneg _))).mp ht0_sum j
        (Finset.mem_univ j)
      have hns := (mul_eq_zero.mp hj).resolve_left (ne_of_gt (hw_pos 0 j))
      exact Complex.normSq_eq_zero.mp hns
    ext a
    have hrec : (3 : ℂ) * v a =
        ∑ j : Fin 3, mubVec3 0 j a * (∑ b : Fin 3, star (mubVec3 0 j b) * v b) := by
      symm
      calc
        ∑ j : Fin 3, mubVec3 0 j a * (∑ b : Fin 3, star (mubVec3 0 j b) * v b)
            = ∑ b : Fin 3,
                (∑ j : Fin 3, mubVec3 0 j a * star (mubVec3 0 j b)) * v b := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ b : Fin 3, (if a = b then (3 : ℂ) else 0) * v b := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M a b)
                (sum_mubVec3_outer 0)
              simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
              rw [h]
              by_cases hab : a = b <;> simp [hab]
        _ = (3 : ℂ) * v a := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hba; simp [hba.symm]
              · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hdot0, mul_zero, Finset.sum_const_zero] at hrec
    exact (mul_eq_zero.mp hrec).resolve_left (by norm_num)
  exact LinearMap.ker_eq_bot.mp hker

private lemma witnessB3_rank : witnessB3.rank = 3 := by
  rw [Matrix.rank, witnessB3_eq_qFrame3_conj]
  have hle : Module.finrank ℂ (LinearMap.range (qFrame3ᴴ * witnessY3 * qFrame3).mulVecLin) ≤ 3 := by
    have hcomp :
        (qFrame3ᴴ * witnessY3 * qFrame3).mulVecLin =
          qFrame3ᴴ.mulVecLin.comp (witnessY3 * qFrame3).mulVecLin := by
      ext v i
      simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hcomp]
    calc
      Module.finrank ℂ (LinearMap.range (qFrame3ᴴ.mulVecLin.comp _))
          ≤ Module.finrank ℂ (LinearMap.range qFrame3ᴴ.mulVecLin) :=
            Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
      _ ≤ Module.finrank ℂ (Fin 3 → ℂ) := LinearMap.finrank_range_le _
      _ = 3 := by simp
  have hge : 3 ≤ Module.finrank ℂ
      (LinearMap.range (qFrame3ᴴ * witnessY3 * qFrame3).mulVecLin) := by
    let ι : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) :=
      { toFun := fun v m => if h : m.val < 3 then v ⟨m.val, h⟩ else 0
        map_add' := fun u v => by
          ext m
          simp only [Pi.add_apply]
          by_cases h : m.val < 3 <;> simp [h]
        map_smul' := fun r v => by
          ext m
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          by_cases h : m.val < 3 <;> simp [h] }
    let π : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun x z => x ⟨z.val, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcomp : π.comp ((qFrame3ᴴ * witnessY3 * qFrame3).mulVecLin.comp ι) =
        witnessY3.mulVecLin := by
      apply LinearMap.ext
      intro v
      funext a
      simp only [LinearMap.comp_apply, π, ι, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three]
      have h0 : (qFrame3ᴴ * witnessY3 * qFrame3) ⟨a.val, by omega⟩ 0 = witnessY3 a 0 :=
        qFrame3_conj_topLeft witnessY3 a 0
      have h1 : (qFrame3ᴴ * witnessY3 * qFrame3) ⟨a.val, by omega⟩ 1 = witnessY3 a 1 :=
        qFrame3_conj_topLeft witnessY3 a 1
      have h2 : (qFrame3ᴴ * witnessY3 * qFrame3) ⟨a.val, by omega⟩ 2 = witnessY3 a 2 :=
        qFrame3_conj_topLeft witnessY3 a 2
      simp [h0, h1, h2]
    have hinj : Function.Injective ((qFrame3ᴴ * witnessY3 * qFrame3).mulVecLin.comp ι) := by
      intro u v huv
      apply witnessY3_mulVec_injective
      have h1 :
          (π.comp ((qFrame3ᴴ * witnessY3 * qFrame3).mulVecLin.comp ι)) u =
          (π.comp ((qFrame3ᴴ * witnessY3 * qFrame3).mulVecLin.comp ι)) v :=
        congrArg π huv
      rw [hcomp] at h1
      exact h1
    calc
      3 = Module.finrank ℂ (Fin 3 → ℂ) := by simp
      _ = Module.finrank ℂ
            (LinearMap.range ((qFrame3ᴴ * witnessY3 * qFrame3).mulVecLin.comp ι)) :=
            (LinearMap.finrank_range_of_inj hinj).symm
      _ ≤ Module.finrank ℂ
            (LinearMap.range (qFrame3ᴴ * witnessY3 * qFrame3).mulVecLin) :=
            Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  omega

/-! ### Section 5: Range of `qFrame3ᴴ` and exact classification of `p = 3` unimodular atoms -/

private lemma toroidal_atom_in_range_qFrame3
    {M : ℕ} (c : Fin M → ℝ) (x : Fin M → Fin 6 → ℂ)
    (hc_pos : ∀ a, 0 < c a)
    (hB : witnessB3 = ∑ a : Fin M, (c a : ℂ) • Matrix.vecMulVec (x a) (star (x a)))
    (a : Fin M) :
    x a = qFrame3ᴴ.mulVec (fun z : Fin 3 => x a ⟨z.val, by omega⟩) := by
  rw [witnessB3_eq_qFrame3_conj] at hB
  ext m
  by_cases hm : m.val < 3
  · have hval := qFrame3_mulVec_fst (fun z : Fin 3 => x a ⟨z.val, by omega⟩) ⟨m.val, hm⟩
    exact hval.symm
  · let η : Fin 6 → ℂ := fun j =>
      if h : j.val < 3 then -qFrame3 ⟨j.val, h⟩ m
      else if j = m then 1 else 0
    have hQη : qFrame3.mulVec η = 0 := by
      ext z
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_six]
      have h0 : qFrame3 z 0 = if z = 0 then 1 else 0 := qFrame3_topLeft z 0
      have h1 : qFrame3 z 1 = if z = 1 then 1 else 0 := qFrame3_topLeft z 1
      have h2 : qFrame3 z 2 = if z = 2 then 1 else 0 := qFrame3_topLeft z 2
      fin_cases z <;> fin_cases m <;>
        simp_all [η]
    have hηBη : ∑ i : Fin 6, ∑ j : Fin 6,
        star (η i) * (qFrame3ᴴ * witnessY3 * qFrame3) i j * η j = 0 := by
      have hstep :
          ∑ i : Fin 6, ∑ j : Fin 6,
            star (η i) * (qFrame3ᴴ * witnessY3 * qFrame3) i j * η j =
          ∑ i : Fin 6, star (η i) * (qFrame3ᴴ.mulVec (witnessY3.mulVec (qFrame3.mulVec η))) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hstep, hQη, Matrix.mulVec_zero, Matrix.mulVec_zero]
      simp
    rw [hB] at hηBη
    have hquad :
        (∑ i : Fin 6, ∑ j : Fin 6,
            star (η i) *
              (∑ b : Fin M, (c b : ℂ) • Matrix.vecMulVec (x b) (star (x b))) i j * η j).re =
          ∑ b : Fin M, c b * Complex.normSq (∑ i : Fin 6, star (η i) * x b i) := by
      have hC :
          ∑ i : Fin 6, ∑ j : Fin 6,
              star (η i) *
                (∑ b : Fin M, (c b : ℂ) • Matrix.vecMulVec (x b) (star (x b))) i j * η j =
            ∑ b : Fin M, (c b : ℂ) *
              ((∑ i : Fin 6, star (η i) * x b i) *
                star (∑ i : Fin 6, star (η i) * x b i)) := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.vecMulVec_apply, Pi.star_apply]
        calc
          _ = ∑ i : Fin 6, ∑ j : Fin 6, ∑ b : Fin M,
                (c b : ℂ) * ((star (η i) * x b i) * (star (x b j) * η j)) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun b _ => by ring
          _ = ∑ b : Fin M, ∑ i : Fin 6, ∑ j : Fin 6,
                (c b : ℂ) * ((star (η i) * x b i) * (star (x b j) * η j)) := by
                rw [Finset.sum_comm]
                calc
                  ∑ j : Fin 6, ∑ i : Fin 6, ∑ b : Fin M, _
                      = ∑ j : Fin 6, ∑ b : Fin M, ∑ i : Fin 6, _ := by
                        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
                  _ = ∑ b : Fin M, ∑ j : Fin 6, ∑ i : Fin 6, _ := Finset.sum_comm
                  _ = ∑ b : Fin M, ∑ i : Fin 6, ∑ j : Fin 6, _ := by
                        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = _ := by
                refine Finset.sum_congr rfl fun b _ => ?_
                have hpull :
                    ∑ i : Fin 6, ∑ j : Fin 6,
                        (c b : ℂ) * ((star (η i) * x b i) * (star (x b j) * η j)) =
                      (c b : ℂ) * ∑ i : Fin 6, ∑ j : Fin 6,
                        ((star (η i) * x b i) * (star (x b j) * η j)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
                rw [hpull]
                congr 1
                rw [star_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [star_mul, star_star]
      rw [hC, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_star_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hre0 : (∑ i : Fin 6, ∑ j : Fin 6,
        star (η i) *
          (∑ b : Fin M, (c b : ℂ) • Matrix.vecMulVec (x b) (star (x b))) i j * η j).re = 0 := by
      rw [hηBη]; simp
    rw [hquad] at hre0
    have hterm0 : c a * Complex.normSq (∑ i : Fin 6, star (η i) * x a i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
        mul_nonneg (le_of_lt (hc_pos b)) (Complex.normSq_nonneg _))).mp hre0 a (Finset.mem_univ a)
    have hdot0 : ∑ i : Fin 6, star (η i) * x a i = 0 :=
      Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (hc_pos a)))
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three]
    simp only [Fin.sum_univ_six] at hdot0
    have hη0 : η 0 = -qFrame3 0 m := by simp [η]
    have hη1 : η 1 = -qFrame3 1 m := by simp [η]
    have hη2 : η 2 = -qFrame3 2 m := by simp [η]
    have hη3 : η 3 = if (3 : Fin 6) = m then 1 else 0 := by simp [η]
    have hη4 : η 4 = if (4 : Fin 6) = m then 1 else 0 := by simp [η]
    have hη5 : η 5 = if (5 : Fin 6) = m then 1 else 0 := by simp [η]
    rw [hη0, hη1, hη2, hη3, hη4, hη5] at hdot0
    fin_cases m
    · exact absurd (by decide : (0 : Fin 6).val < 3) hm
    · exact absurd (by decide : (1 : Fin 6).val < 3) hm
    · exact absurd (by decide : (2 : Fin 6).val < 3) hm
    · simp at hdot0 ⊢
      linear_combination hdot0
    · simp at hdot0 ⊢
      linear_combination hdot0
    · simp at hdot0 ⊢
      linear_combination hdot0

private lemma cube_sub_one_eq (u : ℂ) :
    u ^ 3 - 1 = (u - 1) * (u - zeta3) * (u - zeta3 ^ 2) := by
  linear_combination (u ^ 2 - u * zeta3) * zeta3_sum_zero + zeta3_pow_three

private lemma eq_one_or_zeta3_of_cube_eq_one {u : ℂ} (hu : u ^ 3 = 1) :
    u = 1 ∨ u = zeta3 ∨ u = zeta3 ^ 2 := by
  have h0 : (u - 1) * (u - zeta3) * (u - zeta3 ^ 2) = 0 := by
    rw [← cube_sub_one_eq, hu, sub_self]
  rcases mul_eq_zero.mp h0 with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

private lemma cyclic3_root_classification {z0 z1 z2 : ℂ}
    (h1 : z0 + z1 + z2 = 0)
    (h2 : z0 * z1 + z1 * z2 + z2 * z0 = 0)
    (h3 : z0 * z1 * z2 = 1) :
    (z0 = 1 ∨ z0 = zeta3 ∨ z0 = zeta3 ^ 2) ∧
    (z1 = 1 ∨ z1 = zeta3 ∨ z1 = zeta3 ^ 2) ∧
    (z2 = 1 ∨ z2 = zeta3 ∨ z2 = zeta3 ^ 2) ∧
    z0 ≠ z1 ∧ z1 ≠ z2 ∧ z0 ≠ z2 := by
  have hpoly : ∀ u : ℂ, (u - z0) * (u - z1) * (u - z2) = u ^ 3 - 1 := by
    intro u
    linear_combination -u ^ 2 * h1 + u * h2 - h3
  have hc0 : z0 ^ 3 = 1 := by
    have := hpoly z0; simp at this; exact sub_eq_zero.mp this.symm
  have hc1 : z1 ^ 3 = 1 := by
    have := hpoly z1; simp at this; exact sub_eq_zero.mp this.symm
  have hc2 : z2 ^ 3 = 1 := by
    have := hpoly z2; simp at this; exact sub_eq_zero.mp this.symm
  have h01 : z0 ≠ z1 := by
    intro heq
    have hz2 : z2 = -2 * z0 := by rw [← heq] at h1; linear_combination h1
    have hcontra : (1 : ℂ) = -2 := by
      calc
        (1 : ℂ) = z0 * z1 * z2 := h3.symm
        _ = z0 * z0 * (-2 * z0) := by rw [← heq, hz2]
        _ = -2 * z0 ^ 3 := by ring
        _ = -2 := by rw [hc0]; ring
    norm_num at hcontra
  have h12 : z1 ≠ z2 := by
    intro heq
    have hz0 : z0 = -2 * z1 := by rw [← heq] at h1; linear_combination h1
    have hcontra : (1 : ℂ) = -2 := by
      calc
        (1 : ℂ) = z0 * z1 * z2 := h3.symm
        _ = (-2 * z1) * z1 * z1 := by rw [hz0, ← heq]
        _ = -2 * z1 ^ 3 := by ring
        _ = -2 := by rw [hc1]; ring
    norm_num at hcontra
  have h02 : z0 ≠ z2 := by
    intro heq
    have hz1 : z1 = -2 * z0 := by rw [← heq] at h1; linear_combination h1
    have hcontra : (1 : ℂ) = -2 := by
      calc
        (1 : ℂ) = z0 * z1 * z2 := h3.symm
        _ = z0 * (-2 * z0) * z0 := by rw [hz1, ← heq]
        _ = -2 * z0 ^ 3 := by ring
        _ = -2 := by rw [hc0]; ring
    norm_num at hcontra
  exact ⟨eq_one_or_zeta3_of_cube_eq_one hc0, eq_one_or_zeta3_of_cube_eq_one hc1,
    eq_one_or_zeta3_of_cube_eq_one hc2, h01, h12, h02⟩

private lemma mubVec3_eq_triple (t : Fin 2) (j : Fin 3) (v0 v1 v2 : ℂ)
    (h0 : mubVec3 t j 0 = v0) (h1 : mubVec3 t j 1 = v1) (h2 : mubVec3 t j 2 = v2)
    (c : Fin 3 → ℂ) (hc0 : c 0 = v0) (hc1 : c 1 = v1) (hc2 : c 2 = v2) :
    c = mubVec3 t j := by
  ext i
  fin_cases i
  · exact hc0.trans h0.symm
  · exact hc1.trans h1.symm
  · exact hc2.trans h2.symm

private lemma p3_admissible_atom_eq_mubAtomMat3
    (x : Fin 6 → ℂ) (hx_unim : ∀ m, ‖x m‖ = 1)
    (c : Fin 3 → ℂ) (hx_eq : x = qFrame3ᴴ.mulVec c) :
    ∃ (t : Fin 2) (j : Fin 3),
      Matrix.vecMulVec x (star x) = mubAtomMat3 t j := by
  have hc0_norm : ‖c 0‖ = 1 := by
    have h := hx_unim 0
    rw [hx_eq] at h
    have h0 : qFrame3ᴴ.mulVec c 0 = c 0 := qFrame3_mulVec_fst c 0
    rwa [h0] at h
  let α : ℂ := star (c 0)
  have hα_norm : ‖α‖ = 1 := by rw [norm_star, hc0_norm]
  let c' : Fin 3 → ℂ := α • c
  have hc'0 : c' 0 = 1 := by
    simp only [c', Pi.smul_apply, smul_eq_mul, α]
    exact star_mul_eq_one_of_norm_eq_one hc0_norm
  have hc'_unim : ∀ m : Fin 6, ‖qFrame3ᴴ.mulVec c' m‖ = 1 := by
    intro m
    have hmul : qFrame3ᴴ.mulVec c' m = α * x m := by
      rw [hx_eq]
      simp [c', Matrix.mulVec_smul]
    rw [hmul, norm_mul, hα_norm, one_mul]
    exact hx_unim m
  have hmat_eq :
      Matrix.vecMulVec x (star x) =
        Matrix.vecMulVec (qFrame3ᴴ.mulVec c') (star (qFrame3ᴴ.mulVec c')) := by
    ext m l
    have hm : qFrame3ᴴ.mulVec c' m = α * x m := by rw [hx_eq]; simp [c', Matrix.mulVec_smul]
    have hl : qFrame3ᴴ.mulVec c' l = α * x l := by rw [hx_eq]; simp [c', Matrix.mulVec_smul]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, hm, hl, star_mul]
    calc
      x m * star (x l)
          = (α * star α) * (x m * star (x l)) := by
            rw [mul_star_eq_one_of_norm_eq_one hα_norm, one_mul]
      _ = α * x m * (star (x l) * star α) := by ring
  set a : ℂ := c' 1
  set b : ℂ := c' 2
  have ha_norm : ‖a‖ = 1 := by
    have h := hc'_unim 1
    have h1 : qFrame3ᴴ.mulVec c' 1 = a := qFrame3_mulVec_fst c' 1
    rwa [h1] at h
  have hb_norm : ‖b‖ = 1 := by
    have h := hc'_unim 2
    have h2 : qFrame3ᴴ.mulVec c' 2 = b := qFrame3_mulVec_fst c' 2
    rwa [h2] at h
  have ha_mul : a * star a = 1 := mul_star_eq_one_of_norm_eq_one ha_norm
  have hb_mul : b * star b = 1 := mul_star_eq_one_of_norm_eq_one hb_norm
  -- Extract |1 + a + b|^2 = 3 from m = 3 and |1 + ω² a + ω b|^2 = 3 from m = 4
  have hm3 : (1 + a + b) * (1 + star a + star b) = 3 := by
    have h3 := mul_star_eq_one_of_norm_eq_one (hc'_unim 3)
    have hval3 : qFrame3ᴴ.mulVec c' 3 = ((Real.sqrt 3 : ℂ))⁻¹ * (1 + a + b) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        qFrame3, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hc'0, a, b]
      norm_num [star_mul, star_inv₀, star_ofReal_C]
      ring
    rw [hval3, star_mul, star_inv₀, star_ofReal_C, star_add, star_add, star_one] at h3
    have hsq := inv_sqrt3_mul_inv_sqrt3
    have hprod : (3 : ℂ)⁻¹ * ((1 + a + b) * (1 + star a + star b)) = 1 := by
      calc
        (3 : ℂ)⁻¹ * ((1 + a + b) * (1 + star a + star b))
            = (((Real.sqrt 3 : ℂ))⁻¹ * ((Real.sqrt 3 : ℂ))⁻¹) *
                ((1 + a + b) * (1 + star a + star b)) := by rw [hsq]
        _ = ((Real.sqrt 3 : ℂ))⁻¹ * (1 + a + b) *
              ((1 + star a + star b) * ((Real.sqrt 3 : ℂ))⁻¹) := by ring
        _ = 1 := h3
    calc
      (1 + a + b) * (1 + star a + star b)
          = 3 * ((3 : ℂ)⁻¹ * ((1 + a + b) * (1 + star a + star b))) := by ring
      _ = 3 * 1 := by rw [hprod]
      _ = 3 := mul_one 3
  have hm4 : (1 + zeta3 ^ 2 * a + zeta3 * b) * (1 + zeta3 * star a + zeta3 ^ 2 * star b) = 3 := by
    have h4 := mul_star_eq_one_of_norm_eq_one (hc'_unim 4)
    have hval4 : qFrame3ᴴ.mulVec c' 4 =
        ((Real.sqrt 3 : ℂ))⁻¹ * (1 + zeta3 ^ 2 * a + zeta3 * b) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        qFrame3, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hc'0, a, b]
      norm_num [star_mul, star_inv₀, star_ofReal_C, star_zeta3, star_zeta3_sq]
      linear_combination ((Real.sqrt 3 : ℂ))⁻¹ * c' 2 * zeta3 * zeta3_pow_three
    rw [hval4, star_mul, star_inv₀, star_ofReal_C, star_add, star_add, star_one, star_mul,
      star_mul, star_zeta3, star_zeta3_sq] at h4
    have hsq := inv_sqrt3_mul_inv_sqrt3
    have hprod : (3 : ℂ)⁻¹ *
        ((1 + zeta3 ^ 2 * a + zeta3 * b) * (1 + zeta3 * star a + zeta3 ^ 2 * star b)) = 1 := by
      calc
        (3 : ℂ)⁻¹ *
            ((1 + zeta3 ^ 2 * a + zeta3 * b) * (1 + zeta3 * star a + zeta3 ^ 2 * star b))
            = (((Real.sqrt 3 : ℂ))⁻¹ * ((Real.sqrt 3 : ℂ))⁻¹) *
                ((1 + zeta3 ^ 2 * a + zeta3 * b) * (1 + zeta3 * star a + zeta3 ^ 2 * star b)) := by
              rw [hsq]
        _ = ((Real.sqrt 3 : ℂ))⁻¹ * (1 + zeta3 ^ 2 * a + zeta3 * b) *
              ((1 + star a * zeta3 + star b * zeta3 ^ 2) * ((Real.sqrt 3 : ℂ))⁻¹) := by ring
        _ = 1 := h4
    calc
      (1 + zeta3 ^ 2 * a + zeta3 * b) * (1 + zeta3 * star a + zeta3 ^ 2 * star b)
          = 3 * ((3 : ℂ)⁻¹ *
              ((1 + zeta3 ^ 2 * a + zeta3 * b) * (1 + zeta3 * star a + zeta3 ^ 2 * star b))) := by
            ring
      _ = 3 * 1 := by rw [hprod]
      _ = 3 := mul_one 3
  let z0 : ℂ := a
  let z1 : ℂ := b * star a
  let z2 : ℂ := star b
  let S : ℂ := z0 + z1 + z2
  let T : ℂ := star a + a * star b + b
  have hST1 : S + T = 0 := by
    change (a + b * star a + star b) + (star a + a * star b + b) = 0
    linear_combination hm3 - ha_mul - hb_mul
  have hST2 : zeta3 ^ 2 * S + zeta3 * T = 0 := by
    change zeta3 ^ 2 * (a + b * star a + star b) + zeta3 * (star a + a * star b + b) = 0
    linear_combination hm4 - zeta3 ^ 3 * ha_mul - zeta3 ^ 3 * hb_mul -
      (2 + zeta3 * a * star b) * zeta3_pow_three
  have hS0 : S = 0 := by
    have hmul : (zeta3 ^ 2 - zeta3) * S = 0 := by
      linear_combination hST2 - zeta3 * hST1
    have hne : zeta3 ^ 2 - zeta3 ≠ 0 := by
      intro h0
      have hfac : zeta3 * (zeta3 - 1) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with hz | h1
      · exact zeta3_ne_zero hz
      · exact zeta3_ne_one (sub_eq_zero.mp h1)
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hT0 : T = 0 := by
    linear_combination hST1 - hS0
  have hz1_sum : z0 + z1 + z2 = 0 := hS0
  have hz2_sum : z0 * z1 + z1 * z2 + z2 * z0 = 0 := by
    change a * (b * star a) + (b * star a) * star b + star b * a = 0
    have hT0' : star a + a * star b + b = 0 := hT0
    linear_combination hT0' + b * ha_mul + star a * hb_mul
  have hz3_prod : z0 * z1 * z2 = 1 := by
    change a * (b * star a) * star b = 1
    calc
      a * (b * star a) * star b = (a * star a) * (b * star b) := by ring
      _ = 1 * 1 := by rw [ha_mul, hb_mul]
      _ = 1 := one_mul 1
  rcases cyclic3_root_classification hz1_sum hz2_sum hz3_prod with
    ⟨hz0, hz1, hz2, h01, h12, h02⟩
  have hc'1 : c' 1 = z0 := rfl
  have hc'2 : c' 2 = z0 * z1 := by
    dsimp [z0, z1, a, b]
    calc
      c' 2 = c' 2 * (c' 1 * star (c' 1)) := by rw [ha_mul, mul_one]
      _ = c' 1 * (c' 2 * star (c' 1)) := by ring
  have hfinish : ∀ (t : Fin 2) (j : Fin 3), c' = mubVec3 t j →
      ∃ (t' : Fin 2) (j' : Fin 3), Matrix.vecMulVec x (star x) = mubAtomMat3 t' j' := by
    intro t j hce
    refine ⟨t, j, ?_⟩
    rw [hmat_eq, hce]
    rfl
  have hω3 := zeta3_pow_three
  have hω4 : zeta3 ^ 4 = zeta3 := by
    calc zeta3 ^ 4 = zeta3 ^ 3 * zeta3 := by ring
    _ = zeta3 := by rw [hω3, one_mul]
  have hω6 : zeta3 ^ 6 = 1 := by
    calc zeta3 ^ 6 = (zeta3 ^ 3) ^ 2 := by ring
    _ = 1 := by rw [hω3, one_pow]
  have hω8 : zeta3 ^ 8 = zeta3 ^ 2 := by
    calc zeta3 ^ 8 = (zeta3 ^ 3) ^ 2 * zeta3 ^ 2 := by ring
    _ = zeta3 ^ 2 := by rw [hω3, one_pow, one_mul]
  have hω10 : zeta3 ^ 10 = zeta3 := by
    calc zeta3 ^ 10 = (zeta3 ^ 3) ^ 3 * zeta3 := by ring
    _ = zeta3 := by rw [hω3, one_pow, one_mul]
  have hω12 : zeta3 ^ 12 = 1 := by
    calc zeta3 ^ 12 = (zeta3 ^ 3) ^ 4 := by ring
    _ = 1 := by rw [hω3, one_pow]
  rcases hz0 with e0 | e0 | e0 <;> rcases hz1 with e1 | e1 | e1 <;> rcases hz2 with e2 | e2 | e2
  · exact absurd (e0.trans e1.symm) h01
  · exact absurd (e0.trans e1.symm) h01
  · exact absurd (e0.trans e1.symm) h01
  · exact absurd (e0.trans e2.symm) h02
  · exact absurd (e1.trans e2.symm) h12
  · apply hfinish 1 1
    apply mubVec3_eq_triple 1 1 1 1 zeta3
    · simp [mubVec3]
    · simp [mubVec3, hω3]
    · simp [mubVec3, hω10]
    · exact hc'0
    · rw [hc'1, e0]
    · rw [hc'2, e0, e1, one_mul]
  · exact absurd (e0.trans e2.symm) h02
  · apply hfinish 0 2
    apply mubVec3_eq_triple 0 2 1 1 (zeta3 ^ 2)
    · simp [mubVec3]
    · simp [mubVec3, hω3]
    · simp [mubVec3, hω8]
    · exact hc'0
    · rw [hc'1, e0]
    · rw [hc'2, e0, e1, one_mul]
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e0.trans e2.symm) h02
  · apply hfinish 0 0
    apply mubVec3_eq_triple 0 0 1 zeta3 zeta3
    · simp [mubVec3]
    · simp [mubVec3]
    · simp [mubVec3, hω4]
    · exact hc'0
    · rw [hc'1, e0]
    · rw [hc'2, e0, e1, mul_one]
  · exact absurd (e0.trans e1.symm) h01
  · exact absurd (e0.trans e1.symm) h01
  · exact absurd (e0.trans e1.symm) h01
  · apply hfinish 1 2
    apply mubVec3_eq_triple 1 2 1 zeta3 1
    · simp [mubVec3]
    · simp [mubVec3, hω4]
    · simp [mubVec3, hω12]
    · exact hc'0
    · rw [hc'1, e0]
    · rw [hc'2, e0, e1]
      calc zeta3 * zeta3 ^ 2 = zeta3 ^ 3 := by ring
      _ = 1 := hω3
  · exact absurd (e0.trans e2.symm) h02
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e2.symm) h12
  · apply hfinish 1 0
    apply mubVec3_eq_triple 1 0 1 (zeta3 ^ 2) (zeta3 ^ 2)
    · simp [mubVec3]
    · simp [mubVec3]
    · simp [mubVec3, hω8]
    · exact hc'0
    · rw [hc'1, e0]
    · rw [hc'2, e0, e1, mul_one]
  · exact absurd (e0.trans e2.symm) h02
  · apply hfinish 0 1
    apply mubVec3_eq_triple 0 1 1 (zeta3 ^ 2) 1
    · simp [mubVec3]
    · simp [mubVec3]
    · simp [mubVec3, hω6]
    · exact hc'0
    · rw [hc'1, e0]
    · rw [hc'2, e0, e1]
      calc zeta3 ^ 2 * zeta3 = zeta3 ^ 3 := by ring
      _ = 1 := hω3
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e0.trans e2.symm) h02
  · exact absurd (e0.trans e1.symm) h01
  · exact absurd (e0.trans e1.symm) h01
  · exact absurd (e0.trans e1.symm) h01

/-! ### Section 6: 1-dimensional real kernel of the 6 MUB atoms and rank-5 lower bound -/

private lemma mubAtomMat3_lincomb_ker (d : Fin 2 × Fin 3 → ℝ)
    (h : ∑ tj : Fin 2 × Fin 3, (d tj : ℂ) • mubAtomMat3 tj.1 tj.2 = 0) :
    ∃ lam : ℝ, ∀ tj : Fin 2 × Fin 3, d tj = if tj.1 = 0 then lam else -lam := by
  have hentry : ∀ (a b : Fin 3),
      ∑ t : Fin 2, ∑ j : Fin 3, (d (t, j) : ℂ) * (mubVec3 t j a * star (mubVec3 t j b)) = 0 := by
    intro a b
    have hab := congrArg
      (fun M : Matrix (Fin 6) (Fin 6) ℂ => M ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) h
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      mubAtomMat3, Matrix.vecMulVec_apply, Pi.star_apply, mubAtomVec3, qFrame3_mulVec_fst] at hab
    rwa [Fintype.sum_prod_type] at hab
  have h00_C := hentry 0 0
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, mubVec3_mul_star] at h00_C
  norm_num at h00_C
  have h00 : d (0, 0) + d (0, 1) + d (0, 2) + (d (1, 0) + d (1, 1) + d (1, 2)) = 0 := by
    have hre := congrArg Complex.re h00_C
    simpa using hre
  have h01_C := hentry 0 1
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, mubVec3_mul_star] at h01_C
  norm_num at h01_C
  have h01_comb :
      ((d (0, 2) + d (1, 1) : ℝ) : ℂ) +
      ((d (0, 1) + d (1, 0) : ℝ) : ℂ) * zeta3 +
      ((d (0, 0) + d (1, 2) : ℝ) : ℂ) * zeta3 ^ 2 = 0 := by
    push_cast
    linear_combination h01_C
  rcases real_lincomb_zeta3_eq_zero h01_comb with ⟨h01a, h01b⟩
  have h02_C := hentry 0 2
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, mubVec3_mul_star] at h02_C
  norm_num at h02_C
  have h02_comb :
      ((d (0, 1) + d (1, 2) : ℝ) : ℂ) +
      ((d (0, 2) + d (1, 0) : ℝ) : ℂ) * zeta3 +
      ((d (0, 0) + d (1, 1) : ℝ) : ℂ) * zeta3 ^ 2 = 0 := by
    push_cast
    linear_combination h02_C
  rcases real_lincomb_zeta3_eq_zero h02_comb with ⟨h02a, h02b⟩
  refine ⟨d (0, 0), ?_⟩
  rintro ⟨t, j⟩
  fin_cases t <;> fin_cases j <;> simp <;> linarith

private lemma witnessB3_lower_bound (M : ℕ)
    (hM : HasMixedUnitaryDecomp (hadamard witnessB3) M) :
    5 ≤ M := by
  classical
  rcases schur_mixed_unitary_to_toroidal witnessB3 witnessB3_diag hM with
    ⟨c, x, hc_pos, _, hx_unim, hB_eq⟩
  have hclass : ∀ a : Fin M, ∃ tj : Fin 2 × Fin 3,
      Matrix.vecMulVec (x a) (star (x a)) = mubAtomMat3 tj.1 tj.2 := by
    intro a
    have hr := toroidal_atom_in_range_qFrame3 c x hc_pos hB_eq a
    rcases p3_admissible_atom_eq_mubAtomMat3 (x a) (hx_unim a) _ hr with ⟨t, j, htj⟩
    exact ⟨(t, j), htj⟩
  choose f hf using hclass
  let g : Fin 2 × Fin 3 → ℝ :=
    fun tj => ∑ a ∈ Finset.univ.filter (fun a : Fin M => f a = tj), c a
  have hg_nonneg : ∀ tj : Fin 2 × Fin 3, 0 ≤ g tj := fun tj =>
    Finset.sum_nonneg fun a _ => le_of_lt (hc_pos a)
  have hTg : ∑ tj : Fin 2 × Fin 3, (g tj : ℂ) • mubAtomMat3 tj.1 tj.2 = witnessB3 := by
    rw [hB_eq]
    dsimp [g]
    calc
      ∑ tj : Fin 2 × Fin 3,
          ((∑ a ∈ Finset.univ.filter (fun a : Fin M => f a = tj), c a : ℝ) : ℂ) •
            mubAtomMat3 tj.1 tj.2
          = ∑ tj : Fin 2 × Fin 3,
              ∑ a ∈ Finset.univ.filter (fun a : Fin M => f a = tj),
                (c a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) := by
            refine Finset.sum_congr rfl fun tj _ => ?_
            rw [Complex.ofReal_sum, Finset.sum_smul]
            refine Finset.sum_congr rfl fun a ha => ?_
            have hfa : f a = tj := (Finset.mem_filter.mp ha).2
            rw [hf a, hfa]
      _ = ∑ a : Fin M, (c a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) :=
            Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_univ (f a)) _
  have hTw : ∑ tj : Fin 2 × Fin 3, (witnessW3 tj.1 tj.2 : ℂ) • mubAtomMat3 tj.1 tj.2 =
      witnessB3 := by
    rw [Fintype.sum_prod_type]
    rfl
  have hdiff : ∑ tj : Fin 2 × Fin 3,
      ((g tj - witnessW3 tj.1 tj.2 : ℝ) : ℂ) • mubAtomMat3 tj.1 tj.2 = 0 := by
    have hsub :
        ∑ tj : Fin 2 × Fin 3,
            ((g tj - witnessW3 tj.1 tj.2 : ℝ) : ℂ) • mubAtomMat3 tj.1 tj.2 =
          (∑ tj : Fin 2 × Fin 3, (g tj : ℂ) • mubAtomMat3 tj.1 tj.2) -
            (∑ tj : Fin 2 × Fin 3, (witnessW3 tj.1 tj.2 : ℂ) • mubAtomMat3 tj.1 tj.2) := by
      simp_rw [Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
    rw [hsub, hTg, hTw, sub_self]
  rcases mubAtomMat3_lincomb_ker (fun tj => g tj - witnessW3 tj.1 tj.2) hdiff with ⟨lam, hlam⟩
  have hg_val : ∀ t j, g (t, j) = witnessW3 t j + if t = 0 then lam else -lam := by
    intro t j
    linarith [hlam (t, j)]
  have hmem_of_pos : ∀ tj : Fin 2 × Fin 3, 0 < g tj → tj ∈ Finset.univ.image f := by
    intro tj hpos
    have hne : (Finset.univ.filter fun a : Fin M => f a = tj).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [g, hemp] at hpos
    rcases hne with ⟨a, ha⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
  have hg00_nn : 0 ≤ (1 : ℝ) / 10 + lam := by
    have := hg_nonneg (0, 0)
    simpa [hg_val, witnessW3] using this
  have hg10_nn : 0 ≤ (1 : ℝ) / 10 - lam := by
    have := hg_nonneg (1, 0)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simpa [hg_val, witnessW3, h10, sub_eq_add_neg] using this
  have hpos_01 : 0 < g (0, 1) := by
    have : g (0, 1) = (2 : ℝ) / 10 + lam := by
      have hne : (1 : Fin 3) ≠ 0 := by decide
      simp [hg_val, witnessW3, hne]
    linarith
  have hpos_02 : 0 < g (0, 2) := by
    have : g (0, 2) = (2 : ℝ) / 10 + lam := by
      have hne : (2 : Fin 3) ≠ 0 := by decide
      simp [hg_val, witnessW3, hne]
    linarith
  have hpos_11 : 0 < g (1, 1) := by
    have : g (1, 1) = (2 : ℝ) / 10 - lam := by
      have hne1 : (1 : Fin 2) ≠ 0 := by decide
      have hne2 : (1 : Fin 3) ≠ 0 := by decide
      simp [hg_val, witnessW3, hne1, hne2, sub_eq_add_neg]
    linarith
  have hpos_12 : 0 < g (1, 2) := by
    have : g (1, 2) = (2 : ℝ) / 10 - lam := by
      have hne1 : (1 : Fin 2) ≠ 0 := by decide
      have hne2 : (2 : Fin 3) ≠ 0 := by decide
      simp [hg_val, witnessW3, hne1, hne2, sub_eq_add_neg]
    linarith
  have hcard_image_le : (Finset.univ.image f).card ≤ M := by
    calc
      (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
      _ = M := Fintype.card_fin M
  by_cases hlam_case : 0 < (1 : ℝ) / 10 + lam
  · have hpos_00 : 0 < g (0, 0) := by
      simpa [hg_val, witnessW3] using hlam_case
    let S : Finset (Fin 2 × Fin 3) := {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2)}
    have hS_card : S.card = 5 := by decide
    have hS_sub : S ⊆ Finset.univ.image f := by
      intro tj htj
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at htj
      rcases htj with rfl | rfl | rfl | rfl | rfl
      · exact hmem_of_pos _ hpos_00
      · exact hmem_of_pos _ hpos_01
      · exact hmem_of_pos _ hpos_02
      · exact hmem_of_pos _ hpos_11
      · exact hmem_of_pos _ hpos_12
    calc
      5 = S.card := hS_card.symm
      _ ≤ (Finset.univ.image f).card := Finset.card_le_card hS_sub
      _ ≤ M := hcard_image_le
  · have hpos_10 : 0 < g (1, 0) := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have : g (1, 0) = (1 : ℝ) / 10 - lam := by
        simp [hg_val, witnessW3, h10, sub_eq_add_neg]
      linarith
    let S : Finset (Fin 2 × Fin 3) := {(1, 0), (0, 1), (0, 2), (1, 1), (1, 2)}
    have hS_card : S.card = 5 := by decide
    have hS_sub : S ⊆ Finset.univ.image f := by
      intro tj htj
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at htj
      rcases htj with rfl | rfl | rfl | rfl | rfl
      · exact hmem_of_pos _ hpos_10
      · exact hmem_of_pos _ hpos_01
      · exact hmem_of_pos _ hpos_02
      · exact hmem_of_pos _ hpos_11
      · exact hmem_of_pos _ hpos_12
    calc
      5 = S.card := hS_card.symm
      _ ≤ (Finset.univ.image f).card := Finset.card_le_card hS_sub
      _ ≤ M := hcard_image_le

/-! ### Section 7: Public target theorem (Theorem 7) -/

/-- Theorem 7 (Sharp lower-bound witness at `d = 6`):
There exists a mixed-unitary channel `Φ` on `M_6(ℂ)` of Choi rank `3` whose exact
mixed-unitary rank is `5`. -/
theorem choi_rank_three_witness_rank_five :
    ∃ Φ : Matrix (Fin 6) (Fin 6) ℂ → Matrix (Fin 6) (Fin 6) ℂ,
      IsMixedUnitaryChannel Φ ∧ choiRank Φ = 3 ∧ IsMixedUnitaryRank Φ 5 := by
  refine ⟨hadamard witnessB3, ?_, ?_, ?_⟩
  · exact ⟨5, toroidal_to_schur_mixed_unitary witnessB3 witnessB3_hasToroidal5⟩
  · rw [choiRank_hadamard, witnessB3_rank]
  · exact ⟨toroidal_to_schur_mixed_unitary witnessB3 witnessB3_hasToroidal5,
      witnessB3_lower_bound⟩

end MaximumMixedUnitaryRankChoiThree
