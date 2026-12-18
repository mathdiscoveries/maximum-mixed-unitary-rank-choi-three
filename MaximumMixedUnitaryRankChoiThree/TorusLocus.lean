/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import MaximumMixedUnitaryRankChoiThree.Defs
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Connected.PathConnected

/-!
# Torus Modulus Locus Path-Connected Cover

Proves Theorem 4 (`torus_modulus_locus_covered_by_five`): for all real parameters
`a > 0`, `b > 0`, `c ≥ 0`, the locus
`{(z, w) ∈ ℂ × ℂ : ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ ‖a + b z + c w‖ = 1}`
is covered by at most `5` path-connected subsets contained in the locus (constructed internally via a `4`-piece cover inside the proof).
-/

@[expose] public section

namespace MaximumMixedUnitaryRankChoiThree

private abbrev torusLocus (a b c : ℝ) : Set (ℂ × ℂ) :=
  { p : ℂ × ℂ |
    ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖(a : ℂ) + (b : ℂ) * p.1 + (c : ℂ) * p.2‖ = 1 }

/-- Filter a finite cover of `L` by at most `5` sets whose nonempty pieces are path-connected
down to an indexed cover of at most `5` path-connected subsets of `L`. -/
private lemma filter_nonempty_pathConnected_cover
    {X : Type*} [TopologicalSpace X] {L : Set X}
    (k : ℕ) (hk : k ≤ 5) (T : Fin k → Set X)
    (hT_sub : ∀ j, T j ⊆ L)
    (hT_conn : ∀ j, (T j).Nonempty → IsPathConnected (T j))
    (hL_cov : L ⊆ ⋃ j, T j) :
    ∃ (m : ℕ) (S : Fin m → Set X),
      m ≤ 5 ∧
      (∀ j, S j ⊆ L) ∧
      (∀ j, IsPathConnected (S j)) ∧
      L ⊆ ⋃ j, S j := by
  classical
  let I : Finset (Fin k) := Finset.univ.filter (fun j => (T j).Nonempty)
  let e : ↥I ≃ Fin I.card := Fintype.equivFinOfCardEq (Fintype.card_coe I)
  refine ⟨I.card, fun i => T (e.symm i).1, ?_, ?_, ?_, ?_⟩
  · calc I.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ I
      _ = k := by simp
      _ ≤ 5 := hk
  · intro i
    exact hT_sub (e.symm i).1
  · intro i
    have hmem : (e.symm i).1 ∈ I := (e.symm i).2
    exact hT_conn _ (Finset.mem_filter.mp hmem).2
  · intro x hx
    rcases Set.mem_iUnion.mp (hL_cov hx) with ⟨j, hxj⟩
    have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨x, hxj⟩⟩
    refine Set.mem_iUnion.mpr ⟨e ⟨j, hjI⟩, ?_⟩
    simpa [Equiv.symm_apply_apply] using hxj

/-- Every unit complex number is `exp (θ * I)` for some `θ : ℝ`. -/
private lemma exists_exp_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) = z := by
  refine ⟨z.arg, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at h
  simpa using h

/-- Every unit complex number is `exp ((s * θ) * I)` with `s ∈ {1, -1}` and `θ ∈ [0, π]`. -/
private lemma exists_sign_angle_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ (s : ℝ) (θ : ℝ), (s = 1 ∨ s = -1) ∧ 0 ≤ θ ∧ θ ≤ Real.pi ∧
      Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I) = z := by
  have hexp : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at h
    simpa using h
  by_cases harg : 0 ≤ z.arg
  · exact ⟨1, z.arg, Or.inl rfl, harg, Complex.arg_le_pi z, by simpa using hexp⟩
  · have harg' : z.arg < 0 := lt_of_not_ge harg
    refine ⟨-1, -z.arg, Or.inr rfl, by linarith, ?_, ?_⟩
    · linarith [Complex.neg_pi_lt_arg z]
    · simpa using hexp

/-- For real `a, b` and unit complex `z`, `‖a + b * z‖^2 = a^2 + b^2 + 2 * a * b * z.re`. -/
private lemma norm_real_add_real_mul_sq {a b : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(a : ℂ) + (b : ℂ) * z‖ ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * z.re := by
  have hzsq : z.re * z.re + z.im * z.im = 1 := by
    have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, hz, one_pow] at h1
    exact h1
  have h2 : ‖(a : ℂ) + (b : ℂ) * z‖ ^ 2 = Complex.normSq ((a : ℂ) + (b : ℂ) * z) :=
    (Complex.normSq_eq_norm_sq _).symm
  rw [h2, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.add_im, Complex.mul_im, zero_add]
  nlinarith

/-- For a unit complex number `u` with real part `x ∈ [-1, 1]`, `u = exp (± arccos x * I)`. -/
private lemma exists_sign_arccos_of_norm_eq_one {u : ℂ} {x : ℝ}
    (hu : ‖u‖ = 1) (hre : u.re = x) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Complex.exp (((s * Real.arccos x : ℝ) : ℂ) * Complex.I) = u := by
  have husq : u.re * u.re + u.im * u.im = 1 := by
    have h1 : Complex.normSq u = ‖u‖ ^ 2 := Complex.normSq_eq_norm_sq u
    rw [Complex.normSq_apply, hu, one_pow] at h1
    exact h1
  have hx_sq : x ^ 2 ≤ 1 := by rw [← hre]; nlinarith [sq_nonneg u.im]
  have hx1 : -1 ≤ x := by nlinarith
  have hx2 : x ≤ 1 := by nlinarith
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx1 hx2
  have hsin_sq : (Real.sin (Real.arccos x)) ^ 2 = 1 - x ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by linarith)]
  have him_sq : u.im ^ 2 = (Real.sin (Real.arccos x)) ^ 2 := by
    rw [hsin_sq]
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
  · refine ⟨1, Or.inl rfl, ?_⟩
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
      simp [hcos, hre]
    · rw [Complex.exp_ofReal_mul_I_im]
      simp [him]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
      simp [Real.cos_neg, hcos, hre]
    · rw [Complex.exp_ofReal_mul_I_im]
      simp [Real.sin_neg, him]

/-- Continuous range of `ℝ` is path-connected. -/
private lemma isPathConnected_range_real {X : Type*} [TopologicalSpace X]
    {f : ℝ → X} (hf : Continuous f) :
    IsPathConnected (Set.range f) := by
  rw [← Set.image_univ]
  exact (convex_univ.isPathConnected Set.univ_nonempty).image hf

/-- Case 1: `c = 0`. The locus is either empty or the union of two circles. -/
private lemma torusLocus_case_c_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ (m : ℕ) (S : Fin m → Set (ℂ × ℂ)),
      m ≤ 5 ∧
      (∀ j, S j ⊆ torusLocus a b 0) ∧
      (∀ j, IsPathConnected (S j)) ∧
      torusLocus a b 0 ⊆ ⋃ j, S j := by
  let x₀ : ℝ := (1 - a ^ 2 - b ^ 2) / (2 * a * b)
  have h2ab : 2 * a * b ≠ 0 := by positivity
  by_cases hx : x₀ ^ 2 ≤ 1
  · let y₀ : ℝ := Real.sqrt (1 - x₀ ^ 2)
    have hy₀ : y₀ ^ 2 = 1 - x₀ ^ 2 := Real.sq_sqrt (by linarith)
    let z₀ : ℂ := ⟨x₀, y₀⟩
    let z₁ : ℂ := ⟨x₀, -y₀⟩
    have hz₀_norm : ‖z₀‖ = 1 := by
      have hsq : ‖z₀‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change x₀ * x₀ + y₀ * y₀ = 1
        nlinarith
      nlinarith [norm_nonneg z₀]
    have hz₁_norm : ‖z₁‖ = 1 := by
      have hsq : ‖z₁‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change x₀ * x₀ + (-y₀) * (-y₀) = 1
        nlinarith
      nlinarith [norm_nonneg z₁]
    have hz₀_mod : ‖(a : ℂ) + (b : ℂ) * z₀‖ = 1 := by
      have hsq : ‖(a : ℂ) + (b : ℂ) * z₀‖ ^ 2 = 1 := by
        rw [norm_real_add_real_mul_sq hz₀_norm]
        change a ^ 2 + b ^ 2 + 2 * a * b * x₀ = 1
        dsimp [x₀]
        field_simp [h2ab]
        ring
      nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * z₀)]
    have hz₁_mod : ‖(a : ℂ) + (b : ℂ) * z₁‖ = 1 := by
      have hsq : ‖(a : ℂ) + (b : ℂ) * z₁‖ ^ 2 = 1 := by
        rw [norm_real_add_real_mul_sq hz₁_norm]
        change a ^ 2 + b ^ 2 + 2 * a * b * x₀ = 1
        dsimp [x₀]
        field_simp [h2ab]
        ring
      nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * z₁)]
    let f₀ : ℝ → ℂ × ℂ := fun θ => (z₀, Complex.exp ((θ : ℂ) * Complex.I))
    let f₁ : ℝ → ℂ × ℂ := fun θ => (z₁, Complex.exp ((θ : ℂ) * Complex.I))
    let S : Fin 2 → Set (ℂ × ℂ) := fun j => if j = 0 then Set.range f₀ else Set.range f₁
    refine ⟨2, S, by omega, ?_, ?_, ?_⟩
    · intro j p hp
      fin_cases j
      · rcases hp with ⟨θ, rfl⟩
        refine ⟨hz₀_norm, Complex.norm_exp_ofReal_mul_I θ, ?_⟩
        simpa [f₀] using hz₀_mod
      · rcases hp with ⟨θ, rfl⟩
        refine ⟨hz₁_norm, Complex.norm_exp_ofReal_mul_I θ, ?_⟩
        simpa [f₁] using hz₁_mod
    · intro j
      fin_cases j
      · exact isPathConnected_range_real (by fun_prop)
      · exact isPathConnected_range_real (by fun_prop)
    · intro p ⟨hp1, hp2, hp3⟩
      have hmod : ‖(a : ℂ) + (b : ℂ) * p.1‖ = 1 := by simpa using hp3
      have hsq := norm_real_add_real_mul_sq (a := a) (b := b) hp1
      rw [hmod, one_pow] at hsq
      have hre : p.1.re = x₀ := by
        dsimp [x₀]
        field_simp [h2ab]
        linarith
      have hp1sq : p.1.re * p.1.re + p.1.im * p.1.im = 1 := by
        have h1 : Complex.normSq p.1 = ‖p.1‖ ^ 2 := Complex.normSq_eq_norm_sq p.1
        rw [Complex.normSq_apply, hp1, one_pow] at h1
        exact h1
      have him_sq : p.1.im ^ 2 = y₀ ^ 2 := by
        rw [hy₀, ← hre]
        nlinarith
      rcases exists_exp_of_norm_eq_one hp2 with ⟨θ, hθ⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
      · refine Set.mem_iUnion.mpr ⟨(0 : Fin 2), ?_⟩
        refine ⟨θ, ?_⟩
        ext
        · exact (Complex.ext hre him).symm
        · exact hθ
      · refine Set.mem_iUnion.mpr ⟨(1 : Fin 2), ?_⟩
        refine ⟨θ, ?_⟩
        ext
        · exact (Complex.ext hre him).symm
        · exact hθ
  · refine ⟨0, Fin.elim0, by omega, fun j => j.elim0, fun j => j.elim0, ?_⟩
    intro p ⟨hp1, _, hp3⟩
    exfalso
    have hmod : ‖(a : ℂ) + (b : ℂ) * p.1‖ = 1 := by simpa using hp3
    have hsq := norm_real_add_real_mul_sq (a := a) (b := b) hp1
    rw [hmod, one_pow] at hsq
    have hre : p.1.re = x₀ := by
      dsimp [x₀]
      field_simp [h2ab]
      linarith
    have hp1sq : p.1.re * p.1.re + p.1.im * p.1.im = 1 := by
      have h1 : Complex.normSq p.1 = ‖p.1‖ ^ 2 := Complex.normSq_eq_norm_sq p.1
      rw [Complex.normSq_apply, hp1, one_pow] at h1
      exact h1
    apply hx
    rw [← hre]
    nlinarith [sq_nonneg p.1.im]

/-- Case 2: `a = b = c = 1`. The locus is the exact union of three circles. -/
private lemma torusLocus_case_one_one_one :
    ∃ (m : ℕ) (S : Fin m → Set (ℂ × ℂ)),
      m ≤ 5 ∧
      (∀ j, S j ⊆ torusLocus 1 1 1) ∧
      (∀ j, IsPathConnected (S j)) ∧
      torusLocus 1 1 1 ⊆ ⋃ j, S j := by
  let f₀ : ℝ → ℂ × ℂ := fun θ => ((-1 : ℂ), Complex.exp ((θ : ℂ) * Complex.I))
  let f₁ : ℝ → ℂ × ℂ := fun θ => (Complex.exp ((θ : ℂ) * Complex.I), (-1 : ℂ))
  let f₂ : ℝ → ℂ × ℂ := fun θ =>
    (Complex.exp ((θ : ℂ) * Complex.I), -Complex.exp ((θ : ℂ) * Complex.I))
  let S : Fin 3 → Set (ℂ × ℂ) := fun j =>
    match j with
    | ⟨0, _⟩ => Set.range f₀
    | ⟨1, _⟩ => Set.range f₁
    | ⟨2, _⟩ => Set.range f₂
  refine ⟨3, S, by omega, ?_, ?_, ?_⟩
  · intro j p hp
    fin_cases j
    · rcases hp with ⟨θ, rfl⟩
      refine ⟨by simp [f₀], Complex.norm_exp_ofReal_mul_I θ, ?_⟩
      simp [f₀]
    · rcases hp with ⟨θ, rfl⟩
      refine ⟨Complex.norm_exp_ofReal_mul_I θ, by simp [f₁], ?_⟩
      simp [f₁]
    · rcases hp with ⟨θ, rfl⟩
      refine ⟨Complex.norm_exp_ofReal_mul_I θ, ?_, ?_⟩
      · simp [f₂]
      · simp [f₂]
  · intro j
    fin_cases j
    · exact isPathConnected_range_real (by fun_prop)
    · exact isPathConnected_range_real (by fun_prop)
    · exact isPathConnected_range_real (by fun_prop)
  · intro ⟨z, w⟩ ⟨hz, hw, hzw⟩
    have hz' : z * (starRingEnd ℂ) z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      simp
    have hw' : w * (starRingEnd ℂ) w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
      simp
    have h1 : (1 + z + w) * (1 + (starRingEnd ℂ) z + (starRingEnd ℂ) w) = 1 := by
      have h := Complex.mul_conj (1 + z + w)
      rw [Complex.normSq_eq_norm_sq] at h
      have hnorm : ‖1 + z + w‖ = 1 := by simpa using hzw
      rw [hnorm] at h
      simpa [map_add, map_one] using h
    have hprod : (1 + z) * (1 + w) * (z + w) = 0 := by
      linear_combination
        z * w * h1 - (1 + z + w) * w * hz' - (1 + z + w) * z * hw'
    rcases mul_eq_zero.mp hprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with hz1 | hw1
      · have hz_eq : z = -1 := eq_neg_of_add_eq_zero_right hz1
        rcases exists_exp_of_norm_eq_one hw with ⟨θ, hθ⟩
        refine Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ⟨θ, ?_⟩⟩
        ext
        · exact hz_eq.symm
        · exact hθ
      · have hw_eq : w = -1 := eq_neg_of_add_eq_zero_right hw1
        rcases exists_exp_of_norm_eq_one hz with ⟨θ, hθ⟩
        refine Set.mem_iUnion.mpr ⟨⟨1, by omega⟩, ⟨θ, ?_⟩⟩
        ext
        · exact hθ
        · exact hw_eq.symm
    · have hw_eq : w = -z := eq_neg_of_add_eq_zero_right h3
      rcases exists_exp_of_norm_eq_one hz with ⟨θ, hθ⟩
      refine Set.mem_iUnion.mpr ⟨⟨2, by omega⟩, ⟨θ, ?_⟩⟩
      ext
      · exact hθ
      · simp [f₂, hθ, hw_eq]

/-- Helper signs indexing the four branches `(s₁, s₂) ∈ {±1} × {±1}`. -/
private def branchSign1 : Fin 4 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -1

private def branchSign2 : Fin 4 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => -1

/-- Case 3: `c > 0` and `¬(a = b ∧ c = 1)`. Here `a + b z` never vanishes on the locus, so
four continuous images of a single convex `θ`-interval in `[0, π]` cover the locus. -/
private lemma torusLocus_case_regular {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hreg : ¬(a = b ∧ c = 1)) :
    ∃ (m : ℕ) (S : Fin m → Set (ℂ × ℂ)),
      m ≤ 5 ∧
      (∀ j, S j ⊆ torusLocus a b c) ∧
      (∀ j, IsPathConnected (S j)) ∧
      torusLocus a b c ⊆ ⋃ j, S j := by
  let q : ℝ → ℝ := fun θ => a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ
  let I : Set ℝ := { θ : ℝ | 0 ≤ θ ∧ θ ≤ Real.pi ∧ (1 - c) ^ 2 ≤ q θ ∧ q θ ≤ (1 + c) ^ 2 }
  have hI_conv : Convex ℝ I := by
    rw [convex_iff_ordConnected]
    refine ⟨fun θ₁ h₁ θ₂ h₂ θ hθ => ?_⟩
    have hθ0 : 0 ≤ θ := le_trans h₁.1 hθ.1
    have hθpi : θ ≤ Real.pi := le_trans hθ.2 h₂.2.1
    have hcos_hi : Real.cos θ ≤ Real.cos θ₁ :=
      Real.strictAntiOn_cos.antitoneOn ⟨h₁.1, h₁.2.1⟩ ⟨hθ0, hθpi⟩ hθ.1
    have hcos_lo : Real.cos θ₂ ≤ Real.cos θ :=
      Real.strictAntiOn_cos.antitoneOn ⟨hθ0, hθpi⟩ ⟨h₂.1, h₂.2.1⟩ hθ.2
    have h2ab : 0 < 2 * a * b := by positivity
    refine ⟨hθ0, hθpi, ?_, ?_⟩
    · have hq : q θ₂ ≤ q θ := by dsimp [q]; nlinarith
      exact le_trans h₂.2.2.1 hq
    · have hq : q θ ≤ q θ₁ := by dsimp [q]; nlinarith
      exact le_trans hq h₁.2.2.2
  have hq_pos : ∀ θ ∈ I, 0 < q θ := by
    intro θ hθ
    have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hq_ab : (a - b) ^ 2 ≤ q θ := by
      have h2ab : 0 < 2 * a * b := by positivity
      dsimp [q]
      nlinarith
    by_cases hab : a = b
    · have hc1 : c ≠ 1 := fun h => hreg ⟨hab, h⟩
      have h1c : 0 < (1 - c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hc1.symm)
      exact lt_of_lt_of_le h1c hθ.2.2.1
    · have hab_pos : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
      exact lt_of_lt_of_le hab_pos hq_ab
  let hfun : ℝ → ℝ → ℂ := fun s₁ θ =>
    (a : ℂ) + (b : ℂ) * Complex.exp (((s₁ * θ : ℝ) : ℂ) * Complex.I)
  have hh_sq : ∀ {s₁ : ℝ} (_ : s₁ = 1 ∨ s₁ = -1) (θ : ℝ),
      ‖hfun s₁ θ‖ ^ 2 = q θ := by
    intro s₁ hs₁ θ
    have hnorm1 : ‖Complex.exp (((s₁ * θ : ℝ) : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I (s₁ * θ)
    rw [norm_real_add_real_mul_sq hnorm1, Complex.exp_ofReal_mul_I_re]
    dsimp [q]
    rcases hs₁ with rfl | rfl
    · simp
    · simp [Real.cos_neg]
  have hh_pos : ∀ {s₁ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) {θ : ℝ} (hθ : θ ∈ I),
      0 < ‖hfun s₁ θ‖ := by
    intro s₁ hs₁ θ hθ
    have hsq : 0 < ‖hfun s₁ θ‖ ^ 2 := by
      rw [hh_sq hs₁ θ]
      exact hq_pos θ hθ
    nlinarith [norm_nonneg (hfun s₁ θ)]
  let ψ : ℝ → ℝ → ℝ := fun s₁ θ =>
    (1 - ‖hfun s₁ θ‖ ^ 2 - c ^ 2) / (2 * c * ‖hfun s₁ θ‖)
  have hψ_bounds : ∀ {s₁ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) {θ : ℝ} (hθ : θ ∈ I),
      -1 ≤ ψ s₁ θ ∧ ψ s₁ θ ≤ 1 := by
    intro s₁ hs₁ θ hθ
    set r : ℝ := ‖hfun s₁ θ‖
    have hr_pos : 0 < r := hh_pos hs₁ hθ
    have hr_sq : r ^ 2 = q θ := hh_sq hs₁ θ
    have h2cr : 0 < 2 * c * r := by positivity
    have hlo_sq : (1 - c) ^ 2 ≤ r ^ 2 := by rw [hr_sq]; exact hθ.2.2.1
    have hhi_sq : r ^ 2 ≤ (1 + c) ^ 2 := by rw [hr_sq]; exact hθ.2.2.2
    have h1c_le : 1 - c ≤ r := by nlinarith
    have hc1_le : c - 1 ≤ r := by nlinarith
    have hr_le : r ≤ 1 + c := by nlinarith
    constructor
    · dsimp [ψ]
      rw [le_div_iff₀ h2cr]
      nlinarith
    · dsimp [ψ]
      rw [div_le_iff₀ h2cr]
      nlinarith
  let fmap : Fin 4 → ℝ → ℂ × ℂ := fun j θ =>
    let s₁ := branchSign1 j
    let s₂ := branchSign2 j
    (Complex.exp (((s₁ * θ : ℝ) : ℂ) * Complex.I),
      (hfun s₁ θ / (‖hfun s₁ θ‖ : ℂ)) *
        Complex.exp (((s₂ * Real.arccos (ψ s₁ θ) : ℝ) : ℂ) * Complex.I))
  have hs1 : ∀ j : Fin 4, branchSign1 j = 1 ∨ branchSign1 j = -1 := by
    intro j; fin_cases j <;> simp [branchSign1]
  have hs2 : ∀ j : Fin 4, branchSign2 j = 1 ∨ branchSign2 j = -1 := by
    intro j; fin_cases j <;> simp [branchSign2]
  apply filter_nonempty_pathConnected_cover 4 (by omega) (fun j => fmap j '' I)
  · intro j p hp
    rcases hp with ⟨θ, hθ, rfl⟩
    set s₁ := branchSign1 j
    set s₂ := branchSign2 j
    have hs1j : s₁ = 1 ∨ s₁ = -1 := hs1 j
    have hs2j : s₂ = 1 ∨ s₂ = -1 := hs2 j
    set r : ℝ := ‖hfun s₁ θ‖
    have hr_pos : 0 < r := hh_pos hs1j hθ
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have h2cr_ne : 2 * c * r ≠ 0 := by positivity
    have hnorm_unit : ‖hfun s₁ θ / (r : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
      exact div_self (ne_of_gt hr_pos)
    set u : ℂ := Complex.exp (((s₂ * Real.arccos (ψ s₁ θ) : ℝ) : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hu_re : u.re = ψ s₁ θ := by
      dsimp [u]
      rw [Complex.exp_ofReal_mul_I_re]
      have hbnd := hψ_bounds hs1j hθ
      rcases hs2j with hs2' | hs2'
      · rw [hs2', one_mul, Real.cos_arccos hbnd.1 hbnd.2]
      · rw [hs2', neg_one_mul, Real.cos_neg, Real.cos_arccos hbnd.1 hbnd.2]
    refine ⟨Complex.norm_exp_ofReal_mul_I _, ?_, ?_⟩
    · change ‖(hfun s₁ θ / (r : ℂ)) * u‖ = 1
      rw [norm_mul, hnorm_unit, hu_norm, mul_one]
    · have hfac :
          hfun s₁ θ + (c : ℂ) * ((hfun s₁ θ / (r : ℂ)) * u) =
            (hfun s₁ θ / (r : ℂ)) * ((r : ℂ) + (c : ℂ) * u) := by
        field_simp [hr_ne]
      change ‖hfun s₁ θ + (c : ℂ) * ((hfun s₁ θ / (r : ℂ)) * u)‖ = 1
      rw [hfac, norm_mul, hnorm_unit, one_mul]
      have hsq : ‖(r : ℂ) + (c : ℂ) * u‖ ^ 2 = 1 := by
        rw [norm_real_add_real_mul_sq hu_norm, hu_re]
        change r ^ 2 + c ^ 2 + 2 * r * c * ((1 - r ^ 2 - c ^ 2) / (2 * c * r)) = 1
        field_simp [h2cr_ne]
        ring
      nlinarith [norm_nonneg ((r : ℂ) + (c : ℂ) * u)]
  · intro j hne
    have hI_ne : I.Nonempty := hne.of_image
    have hI_pc : IsPathConnected I := hI_conv.isPathConnected hI_ne
    apply hI_pc.image'
    set s₁ := branchSign1 j
    set s₂ := branchSign2 j
    have hh_cont : Continuous (hfun s₁) := by dsimp [hfun]; fun_prop
    have hr_cont : Continuous (fun θ => ‖hfun s₁ θ‖) := hh_cont.norm
    have hdiv1 : ContinuousOn (fun θ => hfun s₁ θ / (‖hfun s₁ θ‖ : ℂ)) I := by
      refine hh_cont.continuousOn.div (Complex.continuous_ofReal.comp hr_cont).continuousOn ?_
      intro θ hθ
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hh_pos (hs1 j) hθ))
    have hψ_cont : ContinuousOn (ψ s₁) I := by
      dsimp [ψ]
      refine ContinuousOn.div ?_ ?_ ?_
      · exact (continuous_const.sub (hr_cont.pow 2)).sub continuous_const |>.continuousOn
      · exact (continuous_const.mul hr_cont).continuousOn
      · intro θ hθ
        have hr_pos := hh_pos (hs1 j) hθ
        positivity
    have hcos_cont : ContinuousOn
        (fun θ => Complex.exp (((s₂ * Real.arccos (ψ s₁ θ) : ℝ) : ℂ) * Complex.I)) I := by
      have h1 : ContinuousOn (fun θ => s₂ * Real.arccos (ψ s₁ θ)) I :=
        continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn hψ_cont)
      exact Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn h1).mul continuousOn_const)
    have hfst : ContinuousOn
        (fun θ => Complex.exp (((s₁ * θ : ℝ) : ℂ) * Complex.I)) I := by
      have h : Continuous (fun θ : ℝ => Complex.exp (((s₁ * θ : ℝ) : ℂ) * Complex.I)) := by
        fun_prop
      exact h.continuousOn
    exact hfst.prodMk (hdiv1.mul hcos_cont)
  · intro ⟨z, w⟩ ⟨hz, hw, hzw⟩
    rcases exists_sign_angle_of_norm_eq_one hz with ⟨s₁, θ, hs₁, hθ0, hθpi, hz_eq⟩
    have hh_eq : hfun s₁ θ = (a : ℂ) + (b : ℂ) * z := by dsimp [hfun]; rw [hz_eq]
    set r : ℝ := ‖hfun s₁ θ‖
    have hcw : ‖(c : ℂ) * w‖ = c := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc), hw, mul_one]
    have hzw' : ‖hfun s₁ θ + (c : ℂ) * w‖ = 1 := by simpa [hh_eq] using hzw
    have h1_le : 1 ≤ r + c := by
      calc 1 = ‖hfun s₁ θ + (c : ℂ) * w‖ := hzw'.symm
        _ ≤ ‖hfun s₁ θ‖ + ‖(c : ℂ) * w‖ := norm_add_le _ _
        _ = r + c := by rw [hcw]
    have hc_le : c ≤ 1 + r := by
      calc c = ‖(c : ℂ) * w‖ := hcw.symm
        _ = ‖(hfun s₁ θ + (c : ℂ) * w) - hfun s₁ θ‖ := by ring_nf
        _ ≤ ‖hfun s₁ θ + (c : ℂ) * w‖ + ‖hfun s₁ θ‖ := norm_sub_le _ _
        _ = 1 + r := by rw [hzw']
    have hr_le : r ≤ 1 + c := by
      calc r = ‖hfun s₁ θ‖ := rfl
        _ = ‖(hfun s₁ θ + (c : ℂ) * w) - (c : ℂ) * w‖ := by ring_nf
        _ ≤ ‖hfun s₁ θ + (c : ℂ) * w‖ + ‖(c : ℂ) * w‖ := norm_sub_le _ _
        _ = 1 + c := by rw [hzw', hcw]
    have hθI : θ ∈ I := by
      refine ⟨hθ0, hθpi, ?_, ?_⟩
      · rw [← hh_sq hs₁ θ]
        have : |1 - c| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [sq_abs (1 - c)]
      · rw [← hh_sq hs₁ θ]
        nlinarith [norm_nonneg (hfun s₁ θ)]
    have hr_pos : 0 < r := hh_pos hs₁ hθI
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have hh_ne : hfun s₁ θ ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hr_pos)
    have hnorm_unit : ‖hfun s₁ θ / (r : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
      exact div_self (ne_of_gt hr_pos)
    let u : ℂ := w * (hfun s₁ θ / (r : ℂ))⁻¹
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_mul, norm_inv, hw, hnorm_unit]
      simp
    have hw_eq : w = (hfun s₁ θ / (r : ℂ)) * u := by
      dsimp [u]
      field_simp [hr_ne, hh_ne]
    have hrcu : ‖(r : ℂ) + (c : ℂ) * u‖ = 1 := by
      have hfac :
          hfun s₁ θ + (c : ℂ) * w = (hfun s₁ θ / (r : ℂ)) * ((r : ℂ) + (c : ℂ) * u) := by
        rw [hw_eq]
        field_simp [hr_ne]
      have h := hzw'
      rw [hfac, norm_mul, hnorm_unit, one_mul] at h
      exact h
    have hu_re : u.re = ψ s₁ θ := by
      have hsq := norm_real_add_real_mul_sq (a := r) (b := c) hu_norm
      rw [hrcu, one_pow] at hsq
      have h2cr_ne : 2 * c * r ≠ 0 := by positivity
      dsimp [ψ]
      field_simp [h2cr_ne]
      linarith
    rcases exists_sign_arccos_of_norm_eq_one hu_norm hu_re with ⟨s₂, hs₂, hu_eq⟩
    have hj_ex : ∃ j : Fin 4, branchSign1 j = s₁ ∧ branchSign2 j = s₂ := by
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · exact ⟨⟨0, by omega⟩, rfl, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl, rfl⟩
      · exact ⟨⟨3, by omega⟩, rfl, rfl⟩
    rcases hj_ex with ⟨j, hjs1, hjs2⟩
    refine Set.mem_iUnion.mpr ⟨j, ⟨θ, hθI, ?_⟩⟩
    ext
    · simpa [fmap, hjs1] using hz_eq
    · simp only [fmap, hjs1, hjs2, hu_eq]
      exact hw_eq.symm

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
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · exact torusLocus_case_c_zero ha hb
  · by_cases hsing : a = b ∧ c = 1
    · rcases hsing with ⟨rfl, rfl⟩
      by_cases ha1 : a = 1
      · subst ha1
        exact torusLocus_case_one_one_one
      · have hreg : ¬(a = 1 ∧ a = 1) := fun h => ha1 h.1
        rcases torusLocus_case_regular ha zero_lt_one ha hreg with
          ⟨m, S, hm, hsub, hconn, hcov⟩
        refine ⟨m, fun j => Prod.swap '' S j, hm, ?_, ?_, ?_⟩
        · intro j p hp
          rcases hp with ⟨q, hq, rfl⟩
          rcases hsub j hq with ⟨hq1, hq2, hq3⟩
          refine ⟨hq2, hq1, ?_⟩
          have hring :
              (a : ℂ) + (a : ℂ) * q.2 + (1 : ℂ) * q.1 =
                (a : ℂ) + (1 : ℂ) * q.1 + (a : ℂ) * q.2 := by ring
          change ‖(a : ℂ) + (a : ℂ) * q.2 + (1 : ℂ) * q.1‖ = 1
          rw [hring]
          exact hq3
        · intro j
          exact (hconn j).image continuous_swap
        · intro ⟨z, w⟩ ⟨hz, hw, hzw⟩
          have hmem : (w, z) ∈ torusLocus a 1 a := by
            refine ⟨hw, hz, ?_⟩
            have hring :
                (a : ℂ) + (1 : ℂ) * w + (a : ℂ) * z =
                  (a : ℂ) + (a : ℂ) * z + (1 : ℂ) * w := by ring
            change ‖(a : ℂ) + (1 : ℂ) * w + (a : ℂ) * z‖ = 1
            rw [hring]
            exact hzw
          rcases Set.mem_iUnion.mp (hcov hmem) with ⟨j, hj⟩
          exact Set.mem_iUnion.mpr ⟨j, ⟨(w, z), hj, rfl⟩⟩
    · exact torusLocus_case_regular ha hb hc_pos hsing

end MaximumMixedUnitaryRankChoiThree
