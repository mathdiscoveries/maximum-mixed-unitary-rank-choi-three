/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import MaximumMixedUnitaryRankChoiThree.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Fenchel–Bunt Theorem for `≤ n` Path-Connected Pieces in `ℝ^n`

Self-contained pure-kernel proof of standard Carathéodory reduction
(`caratheodory_reduction_step`, `caratheodory_fin_real`) and the Fenchel–Bunt theorem
(`fenchel_bunt_path_connected`) for subsets `A ⊆ (Fin n → ℝ)` covered by at most `n`
path-connected subsets of `A`.
-/

@[expose] public section

namespace MaximumMixedUnitaryRankChoiThree

open scoped BigOperators Matrix

/-- Drop zero-weight atoms from a nonnegative convex combination that has at least one zero
weight, yielding a strictly positive convex combination of strictly fewer points. -/
private lemma drop_zero_weights {n K : ℕ}
    (A : Set (Fin n → ℝ))
    (w : Fin K → ℝ) (y : Fin K → Fin n → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hy : ∀ i, y i ∈ A)
    (i_zero : Fin K) (hi_zero : w i_zero = 0) :
    ∃ (K' : ℕ) (w' : Fin K' → ℝ) (y' : Fin K' → Fin n → ℝ),
      K' < K ∧
      (∀ i, 0 < w' i) ∧
      (∑ i, w' i = 1) ∧
      (∀ i, y' i ∈ A) ∧
      ∑ i, w' i • y' i = ∑ i, w i • y i := by
  classical
  let s : Finset (Fin K) := Finset.univ.filter (fun i => 0 < w i)
  have hs_lt : s.card < K := by
    have hssub : s ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, ?_⟩
      intro heq
      have hmem : i_zero ∈ s := by rw [heq]; exact Finset.mem_univ _
      have hpos : 0 < w i_zero := (Finset.mem_filter.mp hmem).2
      linarith
    calc s.card < (Finset.univ : Finset (Fin K)).card := Finset.card_lt_card hssub
      _ = K := by simp
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨s.card, fun i => w (e i).1, fun i => y (e i).1, hs_lt, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (Finset.mem_filter.mp (e i).2).2
  · have h1 : (∑ i : Fin s.card, w (e i).1) = ∑ j : s, w j.1 :=
      Equiv.sum_comp e (fun j : s => w j.1)
    have h2 : (∑ j : s, w j.1) = ∑ j ∈ s, w j := Finset.sum_coe_sort s w
    have h3 : ∑ j ∈ s, w j = ∑ j : Fin K, w j := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ hj
      have hle : ¬ 0 < w j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      linarith [hw_nonneg j]
    rw [h1, h2, h3, hw_sum]
  · intro i
    exact hy (e i).1
  · have h1 : (∑ i : Fin s.card, w (e i).1 • y (e i).1) = ∑ j : s, w j.1 • y j.1 :=
      Equiv.sum_comp e (fun j : s => w j.1 • y j.1)
    have h2 : (∑ j : s, w j.1 • y j.1) = ∑ j ∈ s, w j • y j :=
      Finset.sum_coe_sort s (fun j => w j • y j)
    have h3 : ∑ j ∈ s, w j • y j = ∑ j : Fin K, w j • y j := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ hj
      have hle : ¬ 0 < w j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hwj : w j = 0 := by linarith [hw_nonneg j]
      simp [hwj]
    rw [h1, h2, h3]

/-- One-step Carathéodory reduction: given a nonnegative convex combination of `K` points
in `A ⊆ (Fin n → ℝ)` that are affinely dependent, there is a strictly positive convex
combination of strictly fewer than `K` points of `A` with the same value. -/
theorem caratheodory_reduction_step {n K : ℕ}
    (A : Set (Fin n → ℝ))
    (w : Fin K → ℝ) (y : Fin K → Fin n → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hy : ∀ i, y i ∈ A)
    (γ : Fin K → ℝ) (hγ_sum : ∑ i, γ i = 0) (hγ_lin : ∑ i, γ i • y i = 0)
    (hγ_ne : ∃ i, γ i ≠ 0) :
    ∃ (K' : ℕ) (w' : Fin K' → ℝ) (y' : Fin K' → Fin n → ℝ),
      K' < K ∧
      (∀ i, 0 < w' i) ∧
      (∑ i, w' i = 1) ∧
      (∀ i, y' i ∈ A) ∧
      ∑ i, w' i • y' i = ∑ i, w i • y i := by
  classical
  by_cases hzero : ∃ i, w i = 0
  · rcases hzero with ⟨i₀, hi₀⟩
    exact drop_zero_weights A w y hw_nonneg hw_sum hy i₀ hi₀
  · push Not at hzero
    have hw_pos : ∀ i, 0 < w i := fun i => lt_of_le_of_ne (hw_nonneg i) (Ne.symm (hzero i))
    have hex_pos : ∃ i : Fin K, 0 < γ i := by
      by_contra hno
      push Not at hno
      have hneg_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin K)), 0 ≤ -γ i :=
        fun i _ => neg_nonneg.mpr (hno i)
      have hneg_sum : ∑ i ∈ (Finset.univ : Finset (Fin K)), (-γ i) = 0 := by
        rw [Finset.sum_neg_distrib, hγ_sum, neg_zero]
      have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hneg_nonneg).mp hneg_sum
      rcases hγ_ne with ⟨i, hi⟩
      have h0 : -γ i = 0 := hall_zero i (Finset.mem_univ i)
      exact hi (neg_eq_zero.mp h0)
    let pos : Finset (Fin K) := Finset.univ.filter (fun i => 0 < γ i)
    have hpos_ne : pos.Nonempty := by
      rcases hex_pos with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
      Finset.exists_min_image pos (fun i => w i / γ i) hpos_ne
    have hγ₀_pos : 0 < γ i₀ := (Finset.mem_filter.mp hi₀_mem).2
    let t : ℝ := w i₀ / γ i₀
    have ht_pos : 0 < t := div_pos (hw_pos i₀) hγ₀_pos
    let w₁ : Fin K → ℝ := fun i => w i - t * γ i
    have hw₁_nonneg : ∀ i, 0 ≤ w₁ i := by
      intro i
      dsimp [w₁]
      by_cases hγi : 0 < γ i
      · have hi_mem : i ∈ pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγi⟩
        have hle : t ≤ w i / γ i := hi₀_min i hi_mem
        have hmul : t * γ i ≤ w i := (le_div_iff₀ hγi).mp hle
        linarith
      · push Not at hγi
        have hmul : t * γ i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hγi
        linarith [hw_pos i]
    have hw₁_zero : w₁ i₀ = 0 := by
      dsimp [w₁, t]
      rw [div_mul_cancel₀ _ (ne_of_gt hγ₀_pos), sub_self]
    have hw₁_sum : ∑ i, w₁ i = 1 := by
      simp only [w₁, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, hγ_sum, mul_zero, sub_zero]
    have hw₁_comb : ∑ i, w₁ i • y i = ∑ i, w i • y i := by
      have hsub : ∑ i, (w i - t * γ i) • y i =
          (∑ i, w i • y i) - t • (∑ i, γ i • y i) := by
        simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, Finset.smul_sum]
      rw [show (∑ i, w₁ i • y i) = ∑ i, (w i - t * γ i) • y i from rfl, hsub, hγ_lin,
        smul_zero, sub_zero]
    obtain ⟨K', w', y', hlt, hw'_pos, hw'_sum, hy', hcomb⟩ :=
      drop_zero_weights A w₁ y hw₁_nonneg hw₁_sum hy i₀ hw₁_zero
    exact ⟨K', w', y', hlt, hw'_pos, hw'_sum, hy', hcomb.trans hw₁_comb⟩

/-- Lift `v : Fin n → ℝ` to `(1, v) : Fin (n + 1) → ℝ`. -/
private def fbLiftVec {n : ℕ} (v : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons 1 v

/-- `(n + 1) × K` matrix whose `i`-th column is `(1, y i)`. -/
private def fbLiftMatrix {n K : ℕ} (y : Fin K → Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin K) ℝ :=
  Matrix.of fun r i => fbLiftVec (y i) r

private lemma fbLiftMatrix_mulVec_eq_zero_iff {n K : ℕ}
    (y : Fin K → Fin n → ℝ) (c : Fin K → ℝ) :
    (fbLiftMatrix y).mulVec c = 0 ↔ (∑ i, c i = 0 ∧ ∑ i, c i • y i = 0) := by
  constructor
  · intro h
    constructor
    · have h0 := congr_fun h 0
      simpa [Matrix.mulVec, dotProduct, fbLiftMatrix, fbLiftVec] using h0
    · ext k
      have hk := congr_fun h k.succ
      simp only [Matrix.mulVec, dotProduct, fbLiftMatrix, fbLiftVec, Matrix.of_apply,
        Fin.cons_succ, Pi.zero_apply] at hk
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hk]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rintro ⟨hsum, hlin⟩
    ext r
    refine Fin.cases ?_ ?_ r
    · simp only [Matrix.mulVec, dotProduct, fbLiftMatrix, fbLiftVec, Matrix.of_apply,
        Fin.cons_zero, one_mul, Pi.zero_apply]
      exact hsum
    · intro k
      have hk := congr_fun hlin k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      simp only [Matrix.mulVec, dotProduct, fbLiftMatrix, fbLiftVec, Matrix.of_apply,
        Fin.cons_succ, Pi.zero_apply]
      rw [← hk]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma fbLiftMatrix_mulVec_eq_liftVec_iff {n K : ℕ}
    (y : Fin K → Fin n → ℝ) (c : Fin K → ℝ) (x : Fin n → ℝ) :
    (fbLiftMatrix y).mulVec c = fbLiftVec x ↔ (∑ i, c i = 1 ∧ ∑ i, c i • y i = x) := by
  constructor
  · intro h
    constructor
    · have h0 := congr_fun h 0
      simpa [Matrix.mulVec, dotProduct, fbLiftMatrix, fbLiftVec] using h0
    · ext k
      have hk := congr_fun h k.succ
      simp only [Matrix.mulVec, dotProduct, fbLiftMatrix, fbLiftVec, Matrix.of_apply,
        Fin.cons_succ] at hk
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hk]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rintro ⟨hsum, hlin⟩
    ext r
    refine Fin.cases ?_ ?_ r
    · simp only [Matrix.mulVec, dotProduct, fbLiftMatrix, fbLiftVec, Matrix.of_apply,
        Fin.cons_zero, one_mul]
      exact hsum
    · intro k
      have hk := congr_fun hlin k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
      simp only [Matrix.mulVec, dotProduct, fbLiftMatrix, fbLiftVec, Matrix.of_apply,
        Fin.cons_succ]
      rw [← hk]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Any `K > n + 1` points in `Fin n → ℝ` are affinely dependent. -/
private lemma exists_affine_dep_of_gt {n K : ℕ} (hK : n + 1 < K)
    (y : Fin K → Fin n → ℝ) :
    ∃ γ : Fin K → ℝ, ∑ i, γ i = 0 ∧ ∑ i, γ i • y i = 0 ∧ ∃ i, γ i ≠ 0 := by
  let f : (Fin K → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) := Matrix.mulVecLin (fbLiftMatrix y)
  have hker : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
    have hle : Module.finrank ℝ (Fin K → ℝ) ≤ Module.finrank ℝ (Fin (n + 1) → ℝ) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  obtain ⟨γ, hγ_ker, hγ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hmul : (fbLiftMatrix y).mulVec γ = 0 := by
    simpa [f, Matrix.mulVecLin_apply] using LinearMap.mem_ker.mp hγ_ker
  obtain ⟨hsum, hlin⟩ := (fbLiftMatrix_mulVec_eq_zero_iff y γ).mp hmul
  have hex : ∃ i, γ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hγ_ne (funext h)
  exact ⟨γ, hsum, hlin, hex⟩

/-- Either a positive convex combination in `A ⊆ (Fin n → ℝ)` reduces to `≤ n` atoms,
or it reduces to `n + 1` affinely independent atoms (`det ≠ 0`). -/
private lemma caratheodory_fin_real_minimal {n : ℕ}
    (A : Set (Fin n → ℝ)) :
    ∀ (M : ℕ) (w : Fin M → ℝ) (y : Fin M → Fin n → ℝ),
      (∀ i, 0 < w i) → (∑ i, w i = 1) → (∀ i, y i ∈ A) →
      (∃ (K : ℕ) (w' : Fin K → ℝ) (y' : Fin K → Fin n → ℝ),
        K ≤ n ∧ (∀ i, 0 < w' i) ∧ (∑ i, w' i = 1) ∧ (∀ i, y' i ∈ A) ∧
        ∑ i, w' i • y' i = ∑ i, w i • y i) ∨
      (∃ (w' : Fin (n + 1) → ℝ) (y' : Fin (n + 1) → Fin n → ℝ),
        (∀ i, 0 < w' i) ∧ (∑ i, w' i = 1) ∧ (∀ i, y' i ∈ A) ∧
        ∑ i, w' i • y' i = ∑ i, w i • y i ∧
        (fbLiftMatrix y').det ≠ 0) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro w y hw_pos hw_sum hy
    by_cases hle : M ≤ n
    · exact Or.inl ⟨M, w, y, hle, hw_pos, hw_sum, hy, rfl⟩
    · by_cases heq : M = n + 1
      · subst heq
        by_cases hdet : (fbLiftMatrix y).det = 0
        · obtain ⟨γ, hγ_ne, hγ_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
          obtain ⟨hγ_sum, hγ_lin⟩ := (fbLiftMatrix_mulVec_eq_zero_iff y γ).mp hγ_mul
          have hγ_ex : ∃ i, γ i ≠ 0 := by
            by_contra h
            push Not at h
            exact hγ_ne (funext h)
          obtain ⟨K', w', y', hlt, hw'_pos, hw'_sum, hy', hcomb⟩ :=
            caratheodory_reduction_step A w y (fun i => le_of_lt (hw_pos i)) hw_sum hy
              γ hγ_sum hγ_lin hγ_ex
          exact Or.inl ⟨K', w', y', Nat.lt_succ_iff.mp hlt, hw'_pos, hw'_sum, hy', hcomb⟩
        · exact Or.inr ⟨w, y, hw_pos, hw_sum, hy, rfl, hdet⟩
      · have hgt : n + 1 < M := by omega
        obtain ⟨γ, hγ_sum, hγ_lin, hγ_ex⟩ := exists_affine_dep_of_gt hgt y
        obtain ⟨K', w', y', hlt, hw'_pos, hw'_sum, hy', hcomb⟩ :=
          caratheodory_reduction_step A w y (fun i => le_of_lt (hw_pos i)) hw_sum hy
            γ hγ_sum hγ_lin hγ_ex
        rcases ih K' hlt w' y' hw'_pos hw'_sum hy' with
          ⟨K'', w'', y'', hK'', hw''_pos, hw''_sum, hy'', hcomb''⟩ |
          ⟨w'', y'', hw''_pos, hw''_sum, hy'', hcomb'', hdet''⟩
        · exact Or.inl ⟨K'', w'', y'', hK'', hw''_pos, hw''_sum, hy'', hcomb''.trans hcomb⟩
        · exact Or.inr ⟨w'', y'', hw''_pos, hw''_sum, hy'', hcomb''.trans hcomb, hdet''⟩

/-- Standard Carathéodory theorem in `ℝ^n`: every finite positive convex combination of points
of `A ⊆ (Fin n → ℝ)` equals a positive convex combination of at most `n + 1` points of `A`. -/
theorem caratheodory_fin_real {n : ℕ}
    (A : Set (Fin n → ℝ))
    (M : ℕ) (w : Fin M → ℝ) (y : Fin M → Fin n → ℝ)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hy : ∀ i, y i ∈ A) :
    ∃ (K : ℕ) (w' : Fin K → ℝ) (y' : Fin K → Fin n → ℝ),
      K ≤ n + 1 ∧
      (∀ i, 0 < w' i) ∧
      (∑ i, w' i = 1) ∧
      (∀ i, y' i ∈ A) ∧
      ∑ i, w' i • y' i = ∑ i, w i • y i := by
  rcases caratheodory_fin_real_minimal A M w y hw_pos hw_sum hy with
    ⟨K, w', y', hK, hw', hsum', hy', hcomb'⟩ |
    ⟨w', y', hw', hsum', hy', hcomb', _⟩
  · exact ⟨K, w', y', Nat.le_succ_of_le hK, hw', hsum', hy', hcomb'⟩
  · exact ⟨n + 1, w', y', le_rfl, hw', hsum', hy', hcomb'⟩

/-- Clamp a real number to `unitInterval = [0, 1]`. -/
private def fbClamp01 (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma continuous_fbClamp01 : Continuous fbClamp01 :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma fbClamp01_zero : fbClamp01 0 = 0 :=
  Subtype.ext (by simp [fbClamp01])

private lemma fbClamp01_one : fbClamp01 1 = 1 :=
  Subtype.ext (by simp [fbClamp01])

/-- Continuity of a finite pointwise minimum `Finset.inf'` on a subset of `ℝ`. -/
private lemma continuousOn_finset_inf' {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (hs : s.Nonempty)
    {u : Set ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) u) :
    ContinuousOn (fun t => s.inf' hs (fun i => f i t)) u := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · have h1 : ContinuousOn (f a) u := hf a (Finset.mem_insert_self a t)
      have h2 : ContinuousOn (fun x => t.inf' ht (fun i => f i x)) u :=
        ih ht (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hinf : ContinuousOn (fun x => f a x ⊓ t.inf' ht (fun i => f i x)) u :=
        h1.inf h2
      refine hinf.congr fun x _ => ?_
      exact Finset.inf'_insert ht (fun i => f i x)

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
  classical
  have _ := hn
  rcases caratheodory_fin_real_minimal A M w y hw_pos hw_sum hy with
    ⟨K, w', y', hK, hw', hsum', hy', hcomb'⟩ |
    ⟨w₁, y₁, hw₁_pos, hw₁_sum, hy₁, hcomb₁, hdet₁⟩
  · exact ⟨K, w', y', hK, hw', hsum', hy', hcomb'⟩
  · set x : Fin n → ℝ := ∑ i, w₁ i • y₁ i
    have hpiece : ∀ i : Fin (n + 1), ∃ j : Fin m, y₁ i ∈ S j :=
      fun i => Set.mem_iUnion.mp (hA_cov (hy₁ i))
    let piece : Fin (n + 1) → Fin m := fun i => Classical.choose (hpiece i)
    have hpiece_mem : ∀ i, y₁ i ∈ S (piece i) :=
      fun i => Classical.choose_spec (hpiece i)
    have hcard : Fintype.card (Fin m) < Fintype.card (Fin (n + 1)) := by
      simp only [Fintype.card_fin]
      omega
    obtain ⟨i₀, i₁, hi_ne, hpeq⟩ := Fintype.exists_ne_map_eq_of_card_lt piece hcard
    let j₀ : Fin m := piece i₀
    have hyi₀ : y₁ i₀ ∈ S j₀ := hpiece_mem i₀
    have hyi₁ : y₁ i₁ ∈ S j₀ := by
      have h := hpiece_mem i₁
      rwa [← hpeq] at h
    obtain ⟨γ, hγ_mem⟩ := (hS_conn j₀).joinedIn (y₁ i₀) hyi₀ (y₁ i₁) hyi₁
    let γ_ext : ℝ → Fin n → ℝ := fun t => γ (fbClamp01 t)
    have hγ_ext_cont : Continuous γ_ext := γ.continuous.comp continuous_fbClamp01
    have hγ_ext_zero : γ_ext 0 = y₁ i₀ := by simp [γ_ext, fbClamp01_zero]
    have hγ_ext_one : γ_ext 1 = y₁ i₁ := by simp [γ_ext, fbClamp01_one]
    have hγ_ext_mem : ∀ t : ℝ, γ_ext t ∈ A := fun t => hS_sub j₀ (hγ_mem (fbClamp01 t))
    let z : ℝ → Fin (n + 1) → Fin n → ℝ := fun t i => if i = i₀ then γ_ext t else y₁ i
    have hz_mem : ∀ t i, z t i ∈ A := by
      intro t i
      dsimp [z]
      split_ifs
      · exact hγ_ext_mem t
      · exact hy₁ i
    have hz_zero : z 0 = y₁ := by
      ext i k
      dsimp [z]
      split_ifs with h
      · subst h
        simp [hγ_ext_zero]
      · rfl
    have hz_cont : ∀ i, Continuous (fun t => z t i) := by
      intro i
      dsimp [z]
      split_ifs
      · exact hγ_ext_cont
      · exact continuous_const
    let B : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun t => fbLiftMatrix (z t)
    have hB_cont : Continuous B := by
      refine continuous_pi fun r => continuous_pi fun i => ?_
      refine Fin.cases ?_ ?_ r
      · simp only [B, fbLiftMatrix, fbLiftVec, Matrix.of_apply, Fin.cons_zero]
        exact continuous_const
      · intro k
        simp only [B, fbLiftMatrix, fbLiftVec, Matrix.of_apply, Fin.cons_succ]
        exact (continuous_apply k).comp (hz_cont i)
    let Δ : ℝ → ℝ := fun t => (B t).det
    have hΔ_cont : Continuous Δ := hB_cont.matrix_det
    have hΔ_zero : Δ 0 ≠ 0 := by simpa [Δ, B, hz_zero] using hdet₁
    have hΔ_one : Δ 1 = 0 := by
      apply Matrix.det_zero_of_column_eq hi_ne
      intro r
      simp [B, fbLiftMatrix, z, hi_ne.symm, hγ_ext_one]
    let Z : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ Δ ⁻¹' {0}
    have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_singleton.preimage hΔ_cont)
    have hZ_ne : Z.Nonempty := ⟨1, ⟨⟨zero_le_one, le_rfl⟩, hΔ_one⟩⟩
    have hZ_bdd : BddBelow Z := ⟨0, fun t ht => ht.1.1⟩
    let t₁ : ℝ := sInf Z
    have ht₁_mem : t₁ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have ht₁_nonneg : 0 ≤ t₁ := ht₁_mem.1.1
    have ht₁_le_one : t₁ ≤ 1 := ht₁_mem.1.2
    have hΔ_t₁ : Δ t₁ = 0 := ht₁_mem.2
    have ht₁_pos : 0 < t₁ := by
      refine lt_of_le_of_ne ht₁_nonneg ?_
      intro h
      rw [← h] at hΔ_t₁
      exact hΔ_zero hΔ_t₁
    have hΔ_ne : ∀ t, 0 ≤ t → t < t₁ → Δ t ≠ 0 := by
      intro t ht0 htt₁ hΔt
      have htZ : t ∈ Z := ⟨⟨ht0, le_trans (le_of_lt htt₁) ht₁_le_one⟩, hΔt⟩
      have hle : t₁ ≤ t := csInf_le hZ_bdd htZ
      linarith
    let c : ℝ → Fin (n + 1) → ℝ := fun t => (Δ t)⁻¹ • ((B t).adjugate.mulVec (fbLiftVec x))
    have hc_sol : ∀ t, Δ t ≠ 0 → (B t).mulVec (c t) = fbLiftVec x := by
      intro t hΔt
      dsimp [c]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate]
      have h1 : ((B t).det • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).mulVec (fbLiftVec x) =
          Δ t • fbLiftVec x := by
        ext r
        simp [Δ, Matrix.mulVec, dotProduct, Matrix.one_apply]
      rw [h1, smul_smul, inv_mul_cancel₀ hΔt, one_smul]
    have hB0_w₁ : (B 0).mulVec w₁ = fbLiftVec x := by
      rw [show B 0 = fbLiftMatrix y₁ by simp [B, hz_zero]]
      exact (fbLiftMatrix_mulVec_eq_liftVec_iff y₁ w₁ x).mpr ⟨hw₁_sum, rfl⟩
    have hc_zero : c 0 = w₁ := by
      by_contra hne
      have hsub_ne : c 0 - w₁ ≠ 0 := sub_ne_zero.mpr hne
      have hsub_mul : (B 0).mulVec (c 0 - w₁) = 0 := by
        rw [Matrix.mulVec_sub, hc_sol 0 hΔ_zero, hB0_w₁, sub_self]
      exact hΔ_zero ((Matrix.exists_mulVec_eq_zero_iff).mp ⟨c 0 - w₁, hsub_ne, hsub_mul⟩)
    have hadj_vec_cont : Continuous (fun t => (B t).adjugate.mulVec (fbLiftVec x)) := by
      refine continuous_pi fun r => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ =>
        (((continuous_apply j).comp ((continuous_apply r).comp hB_cont.matrix_adjugate)).mul
          continuous_const)
    have hc_contAt : ∀ t, Δ t ≠ 0 → ContinuousAt c t := by
      intro t hΔt
      exact (hΔ_cont.continuousAt.inv₀ hΔt).smul hadj_vec_cont.continuousAt
    by_cases hcaseA : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ < t₁ ∧ ∃ i, c t₀ i ≤ 0
    · rcases hcaseA with ⟨t₀, ht₀_nonneg, ht₀_lt, i_neg, hi_neg⟩
      have hc_contOn : ContinuousOn c (Set.Icc 0 t₀) := fun t ht =>
        (hc_contAt t (hΔ_ne t ht.1 (lt_of_le_of_lt ht.2 ht₀_lt))).continuousWithinAt
      let minCoord : ℝ → ℝ :=
        fun t => Finset.univ.inf' Finset.univ_nonempty (fun i => c t i)
      have hmin_cont : ContinuousOn minCoord (Set.Icc 0 t₀) :=
        continuousOn_finset_inf' Finset.univ_nonempty fun i _ =>
          (continuous_apply i).comp_continuousOn hc_contOn
      have hmin_zero : 0 < minCoord 0 :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => by
          rw [hc_zero]
          exact hw₁_pos i
      have hmin_t₀ : minCoord t₀ ≤ 0 :=
        le_trans (Finset.inf'_le (fun i => c t₀ i) (Finset.mem_univ i_neg)) hi_neg
      have h0_mem : (0 : ℝ) ∈ Set.Icc (minCoord t₀) (minCoord 0) :=
        ⟨hmin_t₀, le_of_lt hmin_zero⟩
      obtain ⟨t_star, ht_star_mem, hmin_star⟩ :=
        intermediate_value_Icc' ht₀_nonneg hmin_cont h0_mem
      have hΔ_star : Δ t_star ≠ 0 :=
        hΔ_ne t_star ht_star_mem.1 (lt_of_le_of_lt ht_star_mem.2 ht₀_lt)
      obtain ⟨hsum_star, hcomb_star⟩ :=
        (fbLiftMatrix_mulVec_eq_liftVec_iff (z t_star) (c t_star) x).mp (hc_sol t_star hΔ_star)
      have hc_star_nonneg : ∀ i, 0 ≤ c t_star i := fun i => by
        rw [← hmin_star]
        exact Finset.inf'_le (fun j => c t_star j) (Finset.mem_univ i)
      obtain ⟨i_zero, _, hi_zero⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => c t_star i)
      have hc_star_zero : c t_star i_zero = 0 := by linarith
      obtain ⟨K', w', y', hK'_lt, hw'_pos, hw'_sum, hy', hcomb'⟩ :=
        drop_zero_weights A (c t_star) (z t_star) hc_star_nonneg hsum_star (hz_mem t_star)
          i_zero hc_star_zero
      exact ⟨K', w', y', Nat.lt_succ_iff.mp hK'_lt, hw'_pos, hw'_sum, hy',
        hcomb'.trans (hcomb_star.trans hcomb₁)⟩
    · push Not at hcaseA
      let s : ℕ → ℝ := fun k => t₁ * (1 - 1 / ((k : ℝ) + 2))
      have hs_mem : ∀ k, 0 ≤ s k ∧ s k < t₁ := by
        intro k
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hfrac_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
        have hfrac_lt : 1 / ((k : ℝ) + 2) < 1 := by
          rw [div_lt_one hk2]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        constructor
        · exact mul_nonneg (le_of_lt ht₁_pos) (by linarith)
        · nlinarith
      have hs_tendsto : Filter.Tendsto s Filter.atTop (nhds t₁) := by
        have h1 : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 2) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
        have h2 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2))
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop h1
        have h3 : Filter.Tendsto (fun k : ℕ => t₁ * (1 - (1 : ℝ) / ((k : ℝ) + 2)))
            Filter.atTop (nhds (t₁ * (1 - 0))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub h2)
        simpa [s] using h3
      let cube : Set (Fin (n + 1) → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
      have hcube_compact : IsCompact cube := isCompact_univ_pi (fun _ => isCompact_Icc)
      have hcs_sol : ∀ k, ∑ i, c (s k) i = 1 ∧ ∑ i, c (s k) i • z (s k) i = x := fun k =>
        (fbLiftMatrix_mulVec_eq_liftVec_iff (z (s k)) (c (s k)) x).mp
          (hc_sol (s k) (hΔ_ne (s k) (hs_mem k).1 (hs_mem k).2))
      have hcs_cube : ∀ k, c (s k) ∈ cube := by
        intro k i _
        have hpos : ∀ j, 0 ≤ c (s k) j := fun j =>
          le_of_lt (hcaseA (s k) (hs_mem k).1 (hs_mem k).2 j)
        refine ⟨hpos i, ?_⟩
        calc c (s k) i ≤ ∑ j : Fin (n + 1), c (s k) j :=
              Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)
          _ = 1 := (hcs_sol k).1
      obtain ⟨v_star, hv_cube, φ, hφ_mono, hv_tendsto⟩ :=
        hcube_compact.tendsto_subseq hcs_cube
      have hv_nonneg : ∀ i, 0 ≤ v_star i := fun i => (hv_cube i (Set.mem_univ i)).1
      have hcsφ_coord : ∀ i,
          Filter.Tendsto (fun k => c (s (φ k)) i) Filter.atTop (nhds (v_star i)) :=
        fun i => ((continuous_apply i).tendsto v_star).comp hv_tendsto
      have hv_sum : ∑ i, v_star i = 1 := by
        have hlim : Filter.Tendsto (fun k => ∑ i : Fin (n + 1), c (s (φ k)) i)
            Filter.atTop (nhds (∑ i : Fin (n + 1), v_star i)) :=
          tendsto_finsetSum _ fun i _ => hcsφ_coord i
        have hconst : (fun k => ∑ i : Fin (n + 1), c (s (φ k)) i) = fun _ => (1 : ℝ) :=
          funext fun k => (hcs_sol (φ k)).1
        rw [hconst] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      have hsφ_tendsto : Filter.Tendsto (fun k => s (φ k)) Filter.atTop (nhds t₁) :=
        hs_tendsto.comp hφ_mono.tendsto_atTop
      have hv_comb : ∑ i, v_star i • z t₁ i = x := by
        have hlim : Filter.Tendsto
            (fun k => ∑ i : Fin (n + 1), c (s (φ k)) i • z (s (φ k)) i)
            Filter.atTop (nhds (∑ i : Fin (n + 1), v_star i • z t₁ i)) := by
          refine tendsto_finsetSum _ fun i _ => ?_
          exact (hcsφ_coord i).smul (((hz_cont i).tendsto t₁).comp hsφ_tendsto)
        have hconst :
            (fun k => ∑ i : Fin (n + 1), c (s (φ k)) i • z (s (φ k)) i) = fun _ => x :=
          funext fun k => (hcs_sol (φ k)).2
        rw [hconst] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      obtain ⟨γ_dep, hγ_ne, hγ_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hΔ_t₁
      obtain ⟨hγ_sum, hγ_lin⟩ := (fbLiftMatrix_mulVec_eq_zero_iff (z t₁) γ_dep).mp hγ_mul
      have hγ_ex : ∃ i, γ_dep i ≠ 0 := by
        by_contra h
        push Not at h
        exact hγ_ne (funext h)
      obtain ⟨K', w', y', hK'_lt, hw'_pos, hw'_sum, hy', hcomb'⟩ :=
        caratheodory_reduction_step A v_star (z t₁) hv_nonneg hv_sum (hz_mem t₁)
          γ_dep hγ_sum hγ_lin hγ_ex
      exact ⟨K', w', y', Nat.lt_succ_iff.mp hK'_lt, hw'_pos, hw'_sum, hy',
        hcomb'.trans (hv_comb.trans hcomb₁)⟩

end MaximumMixedUnitaryRankChoiThree
