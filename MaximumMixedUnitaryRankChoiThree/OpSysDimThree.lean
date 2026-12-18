/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import MaximumMixedUnitaryRankChoiThree.ChannelBasics
public import MaximumMixedUnitaryRankChoiThree.SpectralTools

/-!
# Theorem 2: Exact Mixed-Unitary Rank Three when `r = 3` and `s = 3`

Proves **Theorem 2 (`choi_rank_three_opSys_dim_three`)** (Girard et al., arXiv:2003.14405,
Theorem 5 specialized to `r = 3`) 100% unconditionally in pure-kernel Lean 4:
every mixed-unitary channel `Φ` on `M_d(ℂ)` with Choi rank `3` and operator-system dimension `3`
has exact mixed-unitary rank `3`.

## Proof architecture
1. Normalize `Φ` via `exists_normalized_decomp` so `1 ∈ L := krausSubspace Φ'`. Since `L ≤ S(Φ')`
   and `dim L = 3 = dim S(Φ')`, we have `S(Φ') = L`, making `L` a 3-dimensional unital `*-subalgebra`
   of `M_d(ℂ)`.
2. Extract a unitary basis `{1, U₁, U₂}` of `L` via `exists_unitary_basis_three` and prove
   `U₁ * U₂ = U₂ * U₁` by elementary spectral dichotomy (a 3D unital `*-subalgebra` of `M_d(ℂ)` is
   always commutative).
3. Simultaneously unitarily diagonalize `U₁, U₂` via `exists_unitary_simul_diag_two`, conjugating
   `Φ'` to a channel `Φ''` whose Kraus subspace `L''` is a 3D unital `*-subalgebra` of diagonal
   matrices.
4. Construct the 3 minimal orthogonal projections `E 0, E 1, E 2 ∈ L''` spanning `L''` by
   evaluating on 3 linearly independent diagonal coordinates.
5. Express `Φ''` through its `3 × 3` Hermitian positive semidefinite correlation matrix `G` with
   unit diagonal (`G k k = 1`), factor `G = B * Bᴴ` via `Matrix.IsHermitian.spectral_theorem`,
   apply `exists_unitary_zero_diag_of_trace_zero` to equalize entrywise moduli within each column
   of `C = B * Z` (`Complex.normSq (C k m) = Complex.normSq (C 0 m)` for all `k, m`), and
   read off a mixed-unitary decomposition of length `K ≤ 3`, hence `K = 3` by `choiRank_le_length`.
-/

@[expose] public section

namespace MaximumMixedUnitaryRankChoiThree

open scoped BigOperators Matrix
open Finset

/-! ### Section 1: Commutativity of a 3-Dimensional Unital `*-Subalgebra` -/

private lemma vandermonde_three_eq_zero {x₀ x₁ x₂ g₀ g₁ g₂ : ℂ}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    (e0 : g₀ + g₁ * x₀ + g₂ * (x₀ * x₀) = 0)
    (e1 : g₀ + g₁ * x₁ + g₂ * (x₁ * x₁) = 0)
    (e2 : g₀ + g₁ * x₂ + g₂ * (x₂ * x₂) = 0) :
    g₀ = 0 ∧ g₁ = 0 ∧ g₂ = 0 := by
  have h10 : (x₁ - x₀) * (g₁ + g₂ * (x₁ + x₀)) = 0 := by linear_combination e1 - e0
  have h10' : g₁ + g₂ * (x₁ + x₀) = 0 :=
    (mul_eq_zero.mp h10).resolve_left (sub_ne_zero.mpr h01.symm)
  have h20 : (x₂ - x₀) * (g₁ + g₂ * (x₂ + x₀)) = 0 := by linear_combination e2 - e0
  have h20' : g₁ + g₂ * (x₂ + x₀) = 0 :=
    (mul_eq_zero.mp h20).resolve_left (sub_ne_zero.mpr h02.symm)
  have h21 : g₂ * (x₂ - x₁) = 0 := by linear_combination h20' - h10'
  have hg2 : g₂ = 0 := (mul_eq_zero.mp h21).resolve_right (sub_ne_zero.mpr h12.symm)
  have hg1 : g₁ = 0 := by linear_combination h10' - (x₁ + x₀) * hg2
  have hg0 : g₀ = 0 := by linear_combination e0 - x₀ * hg1 - (x₀ * x₀) * hg2
  exact ⟨hg0, hg1, hg2⟩

private lemma conjTranspose_diagonal_local {d : ℕ} (f : Fin d → ℂ) :
    (Matrix.diagonal f)ᴴ = Matrix.diagonal (fun i => star (f i)) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

/-- In a 3-dimensional unital algebra `L ⊆ M_d(ℂ)`, any non-scalar unitary `U ∈ L` either
commutes with every element of `L` (when `U` has `≥ 3` distinct eigenvalues, so `L = span{1,U,U²}`)
or has exactly `2` distinct eigenvalues and generates an orthogonal projection `P ∈ L`. -/
private lemma unitary_in_three_dim_alg_dichotomy {d : ℕ}
    (L : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hdim : Module.finrank ℂ L = 3)
    (h1 : (1 : Matrix (Fin d) (Fin d) ℂ) ∈ L)
    (hmul : ∀ A ∈ L, ∀ B ∈ L, A * B ∈ L)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU_unit : IsUnitary U) (hU_mem : U ∈ L)
    (hU_not_span1 : U ∉ Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ)} : Set _)) :
    (∀ V ∈ L, U * V = V * U) ∨
    ∃ (P : Matrix (Fin d) (Fin d) ℂ) (α β : ℂ),
      P ∈ L ∧ Pᴴ = P ∧ P * P = P ∧
      U = β • (1 : Matrix (Fin d) (Fin d) ℂ) + (α - β) • P := by
  classical
  obtain ⟨W, μ, hW, _, hdiag⟩ := exists_unitary_diag_of_isUnitary U hU_unit
  have hU_eq_conj : U = W * Matrix.diagonal μ * Wᴴ := by
    calc U = (W * Wᴴ) * U * (W * Wᴴ) := by rw [hW.1, Matrix.one_mul, Matrix.mul_one]
      _ = W * (Wᴴ * U * W) * Wᴴ := by simp [Matrix.mul_assoc]
      _ = W * Matrix.diagonal μ * Wᴴ := by rw [hdiag]
  let S : Finset ℂ := Finset.univ.image μ
  by_cases hcard : 3 ≤ S.card
  · left
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard
    let eT : Fin 3 ≃ T := (Finset.equivFinOfCardEq hT_card).symm
    have hex_idx : ∀ k : Fin 3, ∃ i : Fin d, μ i = (eT k).1 := fun k => by
      have hmem : (eT k).1 ∈ S := hT_sub (eT k).2
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      exact ⟨i, hi⟩
    choose idx hidx using hex_idx
    have hidx_inj : Function.Injective (fun k : Fin 3 => μ (idx k)) := by
      intro k₁ k₂ h
      dsimp only at h
      rw [hidx k₁, hidx k₂] at h
      exact eT.injective (Subtype.ext h)
    have hli : LinearIndependent ℂ ![ (1 : Matrix (Fin d) (Fin d) ℂ), U, U * U ] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : g 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + g 1 • U + g 2 • (U * U) = 0 := by
        simpa [Fin.sum_univ_three] using hg
      have hU2_diag : Wᴴ * (U * U) * W = Matrix.diagonal (fun i => μ i * μ i) := by
        calc Wᴴ * (U * U) * W
            = (Wᴴ * U * W) * (Wᴴ * U * W) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc W Wᴴ, hW.1, Matrix.one_mul]
          _ = Matrix.diagonal μ * Matrix.diagonal μ := by rw [hdiag]
          _ = Matrix.diagonal (fun i => μ i * μ i) := Matrix.diagonal_mul_diagonal μ μ
      have hconj :
          g 0 • (1 : Matrix (Fin d) (Fin d) ℂ) +
          g 1 • Matrix.diagonal μ +
          g 2 • Matrix.diagonal (fun i => μ i * μ i) = 0 := by
        have h := congrArg (fun M => Wᴴ * M * W) hg'
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, hW.2, hdiag, hU2_diag] at h
        exact h
      have heval : ∀ i : Fin d, g 0 + g 1 * μ i + g 2 * (μ i * μ i) = 0 := fun i => by
        have h := congrFun (congrFun hconj i) i
        simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply] using h
      obtain ⟨hg0, hg1, hg2⟩ := vandermonde_three_eq_zero
        (fun h => by have := hidx_inj h; omega)
        (fun h => by have := hidx_inj h; omega)
        (fun h => by have := hidx_inj h; omega)
        (heval (idx 0)) (heval (idx 1)) (heval (idx 2))
      intro k
      fin_cases k <;> assumption
    have hspan_le : Submodule.span ℂ (Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), U, U * U ]) ≤ L := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact h1
      · exact hU_mem
      · exact hmul U hU_mem U hU_mem
    have hspan_fin :
        Module.finrank ℂ
          (Submodule.span ℂ (Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), U, U * U ])) = 3 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hspan_eq :
        Submodule.span ℂ (Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), U, U * U ]) = L :=
      Submodule.eq_of_le_of_finrank_le hspan_le (by omega)
    intro V hV
    rw [← hspan_eq] at hV
    rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp hV with ⟨c, hc⟩
    have hV_eq : V = c 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + c 1 • U + c 2 • (U * U) := by
      simpa [Fin.sum_univ_three] using hc.symm
    rw [hV_eq]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  · have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with h0 | h1' | h2'
    · exfalso
      have hS_empty : S = ∅ := Finset.card_eq_zero.mp h0
      have hU0 : U = 0 := by
        ext i j
        have hmem : μ i ∈ S := Finset.mem_image_of_mem μ (Finset.mem_univ i)
        rw [hS_empty] at hmem
        exact absurd hmem (Finset.notMem_empty _)
      apply hU_not_span1
      rw [hU0]
      exact Submodule.zero_mem _
    · exfalso
      obtain ⟨α, hS_eq⟩ := Finset.card_eq_one.mp h1'
      have hμ_const : ∀ i : Fin d, μ i = α := fun i => by
        have hmem : μ i ∈ S := Finset.mem_image_of_mem μ (Finset.mem_univ i)
        rw [hS_eq, Finset.mem_singleton] at hmem
        exact hmem
      have hdiag_eq : Matrix.diagonal μ = α • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [hμ_const i]
        · simp [hij]
      have hU_scalar : U = α • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        calc U = W * Matrix.diagonal μ * Wᴴ := hU_eq_conj
          _ = W * (α • (1 : Matrix (Fin d) (Fin d) ℂ)) * Wᴴ := by rw [hdiag_eq]
          _ = α • (W * Wᴴ) := by simp
          _ = α • (1 : Matrix (Fin d) (Fin d) ℂ) := by rw [hW.1]
      apply hU_not_span1
      rw [hU_scalar]
      exact Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton _))
    · right
      obtain ⟨α, β, hαβ, hS_eq⟩ := Finset.card_eq_two.mp h2'
      have hsub_ne : α - β ≠ 0 := sub_ne_zero.mpr hαβ
      let P : Matrix (Fin d) (Fin d) ℂ := (α - β)⁻¹ • (U - β • (1 : Matrix (Fin d) (Fin d) ℂ))
      have hP_mem : P ∈ L :=
        Submodule.smul_mem L _ (Submodule.sub_mem L hU_mem (Submodule.smul_mem L _ h1))
      let ind : Fin d → ℂ := fun i => if μ i = α then (1 : ℂ) else 0
      have hP_diag : Wᴴ * P * W = Matrix.diagonal ind := by
        have h1_conj : Wᴴ * (1 : Matrix (Fin d) (Fin d) ℂ) * W = 1 := by
          rw [Matrix.mul_one, hW.2]
        have hcalc : Wᴴ * P * W = (α - β)⁻¹ • (Matrix.diagonal μ - β • 1) := by
          simp only [P, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
            hdiag, h1_conj]
        rw [hcalc]
        ext i j
        by_cases hij : i = j
        · subst hij
          have hmem : μ i ∈ ({α, β} : Finset ℂ) := by
            rw [← hS_eq]; exact Finset.mem_image_of_mem μ (Finset.mem_univ i)
          rcases Finset.mem_insert.mp hmem with hα | hβ
          · simp [ind, hα, inv_mul_cancel₀ hsub_ne]
          · have hβ' : μ i = β := Finset.mem_singleton.mp hβ
            simp [ind, hβ', hαβ.symm]
        · simp [ind, hij]
      have hP_eq : P = W * Matrix.diagonal ind * Wᴴ := by
        calc P = (W * Wᴴ) * P * (W * Wᴴ) := by rw [hW.1, Matrix.one_mul, Matrix.mul_one]
          _ = W * (Wᴴ * P * W) * Wᴴ := by simp [Matrix.mul_assoc]
          _ = W * Matrix.diagonal ind * Wᴴ := by rw [hP_diag]
      have hP_herm : Pᴴ = P := by
        rw [hP_eq]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          conjTranspose_diagonal_local, Matrix.mul_assoc]
        congr 2
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases hμ : μ i = α <;> simp [ind, hμ]
        · simp [hij]
      have hP_idem : P * P = P := by
        rw [hP_eq]
        calc (W * Matrix.diagonal ind * Wᴴ) * (W * Matrix.diagonal ind * Wᴴ)
            = W * Matrix.diagonal ind * (Wᴴ * W) * Matrix.diagonal ind * Wᴴ := by
                simp [Matrix.mul_assoc]
          _ = W * (Matrix.diagonal ind * Matrix.diagonal ind) * Wᴴ := by
                rw [hW.2, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = W * Matrix.diagonal ind * Wᴴ := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2
                ext i j
                by_cases hij : i = j
                · subst hij
                  by_cases hμ : μ i = α <;> simp [ind, hμ]
                · simp [hij]
      have hU_eq : U = β • (1 : Matrix (Fin d) (Fin d) ℂ) + (α - β) • P := by
        dsimp only [P]
        rw [smul_smul, mul_inv_cancel₀ hsub_ne, one_smul]
        abel
      exact ⟨P, α, β, hP_mem, hP_herm, hP_idem, hU_eq⟩

/-- If two Hermitian matrices `P, Q` with `P² = P` satisfy `P * Q ∈ span_ℂ {1, P, Q}`,
then `P` and `Q` commute. -/
private lemma projections_commute_of_prod_mem_span {d : ℕ}
    (P Q : Matrix (Fin d) (Fin d) ℂ)
    (hPh : Pᴴ = P) (hP2 : P * P = P) (hQh : Qᴴ = Q)
    (hPQ : P * Q ∈ Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), P, Q} : Set _)) :
    P * Q = Q * P := by
  have hrange :
      Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), P, Q ] =
        {(1 : Matrix (Fin d) (Fin d) ℂ), P, Q} := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [← hrange] at hPQ
  rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp hPQ with ⟨c, hc⟩
  have hPQ_eq : P * Q = c 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + c 1 • P + c 2 • Q := by
    simpa [Fin.sum_univ_three] using hc.symm
  let R : Matrix (Fin d) (Fin d) ℂ := (1 : Matrix (Fin d) (Fin d) ℂ) - P
  have hRh : Rᴴ = R := by simp [R, hPh]
  have hRP : R * P = 0 := by simp [R, Matrix.sub_mul, hP2]
  have hPR : P * R = 0 := by simp [R, Matrix.mul_sub, hP2]
  have hcomm_of_RQP : R * Q * P = 0 → P * Q = Q * P := fun h0 => by
    have h0' : P * Q * R = 0 := by
      have h := congrArg Matrix.conjTranspose h0
      simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc, hRh, hQh, hPh] using h
    have hQP : Q * P = P * Q * P := by
      have : Q * P - P * Q * P = 0 := by
        simpa [R, Matrix.sub_mul, Matrix.one_mul] using h0
      exact sub_eq_zero.mp this
    have hPQ' : P * Q = P * Q * P := by
      have : P * Q - P * Q * P = 0 := by
        simpa [R, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc] using h0'
      exact sub_eq_zero.mp this
    exact hPQ'.trans hQP.symm
  have hmul1 : c 2 • (R * Q * P) = 0 := by
    have h := congrArg (fun X => R * X * P) hPQ_eq
    have hlhs : R * (P * Q) * P = 0 := by
      calc R * (P * Q) * P = (R * P) * Q * P := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hRP, Matrix.zero_mul, Matrix.zero_mul]
    have hrhs :
        R * (c 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + c 1 • P + c 2 • Q) * P =
          c 2 • (R * Q * P) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hRP, Matrix.zero_mul, smul_zero, zero_add]
    rw [hlhs, hrhs] at h
    exact h.symm
  by_cases hRQP : R * Q * P = 0
  · exact hcomm_of_RQP hRQP
  · have hc2 : c 2 = 0 := (smul_eq_zero.mp hmul1).resolve_right hRQP
    rw [hc2, zero_smul, add_zero] at hPQ_eq
    have hPQR : P * Q * R = 0 := by
      have h := congrArg (fun X => P * X * R) hPQ_eq
      have hlhs : P * (P * Q) * R = P * Q * R := by
        calc P * (P * Q) * R = (P * P) * Q * R := by simp [Matrix.mul_assoc]
          _ = P * Q * R := by rw [hP2]
      have hrhs : P * (c 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + c 1 • P) * R = 0 := by
        have hPPR : P * P * R = 0 := by rw [hP2, hPR]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hPR, hPPR, smul_zero, add_zero]
      rw [hlhs, hrhs] at h
      exact h
    have hRQP0 : R * Q * P = 0 := by
      have h := congrArg Matrix.conjTranspose hPQR
      simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc, hRh, hQh, hPh] using h
    exact absurd hRQP0 hRQP

/-- Any two unitary basis elements `U₁, U₂` extending `{1}` to a 3-dimensional unital
subalgebra `L ⊆ M_d(ℂ)` must commute. -/
private lemma unitary_basis_commute_of_three_dim_alg {d : ℕ}
    (L : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hdim : Module.finrank ℂ L = 3)
    (h1 : (1 : Matrix (Fin d) (Fin d) ℂ) ∈ L)
    (hmul : ∀ A ∈ L, ∀ B ∈ L, A * B ∈ L)
    (U₁ U₂ : Matrix (Fin d) (Fin d) ℂ)
    (hU₁ : IsUnitary U₁) (hU₂ : IsUnitary U₂)
    (hli : LinearIndependent ℂ ![ (1 : Matrix (Fin d) (Fin d) ℂ), U₁, U₂ ])
    (hspan : Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), U₁, U₂} : Set _) = L) :
    U₁ * U₂ = U₂ * U₁ := by
  have hU₁_mem : U₁ ∈ L := hspan ▸ Submodule.subset_span (by simp)
  have hU₂_mem : U₂ ∈ L := hspan ▸ Submodule.subset_span (by simp)
  have hU₁_not1 : U₁ ∉ Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ)} : Set _) := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨α, hα⟩
    have hzero :
        ∑ k : Fin 3, (![α, (-1 : ℂ), 0] k) • ![ (1 : Matrix (Fin d) (Fin d) ℂ), U₁, U₂ ] k = 0 := by
      simp [Fin.sum_univ_three, hα]
    have h10 := (Fintype.linearIndependent_iff.mp hli) ![α, (-1 : ℂ), 0] hzero 1
    norm_num at h10
  have hU₂_not1 : U₂ ∉ Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ)} : Set _) := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨α, hα⟩
    have hzero :
        ∑ k : Fin 3, (![α, 0, (-1 : ℂ)] k) • ![ (1 : Matrix (Fin d) (Fin d) ℂ), U₁, U₂ ] k = 0 := by
      simp [Fin.sum_univ_three, hα]
    have h20 := (Fintype.linearIndependent_iff.mp hli) ![α, 0, (-1 : ℂ)] hzero 2
    norm_num at h20
  rcases unitary_in_three_dim_alg_dichotomy L hdim h1 hmul U₁ hU₁ hU₁_mem hU₁_not1 with
    hcomm1 | ⟨P, α₁, β₁, hP_mem, hPh, hP2, hU₁_eq⟩
  · exact hcomm1 U₂ hU₂_mem
  · rcases unitary_in_three_dim_alg_dichotomy L hdim h1 hmul U₂ hU₂ hU₂_mem hU₂_not1 with
      hcomm2 | ⟨Q, α₂, β₂, hQ_mem, hQh, _, hU₂_eq⟩
    · exact (hcomm2 U₁ hU₁_mem).symm
    · have hL_le_PQ : L ≤ Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), P, Q} : Set _) := by
        rw [← hspan, Submodule.span_le]
        rintro A (rfl | rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · rw [hU₁_eq]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        · rw [hU₂_eq]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hPQ_comm : P * Q = Q * P :=
        projections_commute_of_prod_mem_span P Q hPh hP2 hQh
          (hL_le_PQ (hmul P hP_mem Q hQ_mem))
      rw [hU₁_eq, hU₂_eq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hPQ_comm]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring

/-! ### Section 2: Diagonal 3D Unital `*-Subalgebra` and Minimal Orthogonal Projections -/

/-- Any 3-dimensional subspace `L` of diagonal `d × d` matrices admits 3 diagonal coordinates
`idx : Fin 3 → Fin d` whose evaluation map `A ↦ fun k => A (idx k) (idx k)` is a `ℂ`-linear
equivalence `L ≃ₗ[ℂ] (Fin 3 → ℂ)`. -/
private lemma exists_three_diag_eval_indices {d : ℕ}
    (L : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hdim : Module.finrank ℂ L = 3)
    (hdiag : ∀ A ∈ L, ∀ i j : Fin d, i ≠ j → A i j = 0) :
    ∃ (idx : Fin 3 → Fin d) (ev : L ≃ₗ[ℂ] (Fin 3 → ℂ)),
      ∀ (A : L) (k : Fin 3), ev A k = A.1 (idx k) (idx k) := by
  classical
  let b := Module.finBasisOfFinrankEq ℂ L hdim
  let D : Matrix (Fin d) (Fin 3) ℂ := Matrix.of fun i k => (b k).1 i i
  have hker_D : LinearMap.ker D.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hM_mem : ∑ k : Fin 3, c k • (b k).1 ∈ L :=
      Submodule.sum_mem L fun k _ => Submodule.smul_mem L _ (b k).2
    have hM_zero : ∑ k : Fin 3, c k • (b k).1 = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hi := congrFun hc i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, D, Matrix.of_apply,
          Pi.zero_apply] at hi
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
        simpa [mul_comm] using hi
      · exact hdiag _ hM_mem i j hij
    have hsub : ∑ k : Fin 3, c k • b k = 0 := Subtype.ext (by simpa using hM_zero)
    funext k
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) c hsub k
  have hD_rank : D.rank = 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
    rw [hker_D, finrank_bot, add_zero, Module.finrank_fin_fun] at h
    exact h
  have hDT_rank : Dᵀ.rank = 3 := by rw [Matrix.rank_transpose, hD_rank]
  let r : Fin d → (Fin 3 → ℂ) := fun i k => D i k
  have hrange_DT : LinearMap.range Dᵀ.mulVecLin = Submodule.span ℂ (Set.range r) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hsum : Dᵀ.mulVecLin v = ∑ i : Fin d, v i • r i := by
        ext k
        simp [Matrix.vecMul, dotProduct, r]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      ext k
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, r]
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi; simp [Pi.single_eq_of_ne hxi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  have hfin_R : Module.finrank ℂ (Submodule.span ℂ (Set.range r)) = 3 := by
    rw [← hrange_DT]; exact hDT_rank
  -- Extract 3 linearly independent rows r i₀, r i₁, r i₂
  have hex0 : ∃ i₀ : Fin d, r i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : Submodule.span ℂ (Set.range r) = ⊥ := by
      rw [eq_bot_iff, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hall i
    rw [hbot, finrank_bot] at hfin_R
    omega
  rcases hex0 with ⟨i₀, hi₀⟩
  have hex1 : ∃ i₁ : Fin d, r i₁ ∉ Submodule.span ℂ ({r i₀} : Set _) := by
    by_contra hall
    push Not at hall
    have hle : Submodule.span ℂ (Set.range r) ≤ Submodule.span ℂ ({r i₀} : Set _) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hall i
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank ℂ (Submodule.span ℂ ({r i₀} : Set _)) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℂ) ({r i₀} : Set _)
    omega
  rcases hex1 with ⟨i₁, hi₁⟩
  have hex2 : ∃ i₂ : Fin d, r i₂ ∉ Submodule.span ℂ ({r i₀, r i₁} : Set _) := by
    by_contra hall
    push Not at hall
    have hle : Submodule.span ℂ (Set.range r) ≤ Submodule.span ℂ ({r i₀, r i₁} : Set _) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hall i
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank ℂ (Submodule.span ℂ ({r i₀, r i₁} : Set _)) ≤ 2 := by
      have hcard : ({r i₀, r i₁} : Set (Fin 3 → ℂ)).toFinset.card ≤ 2 := by
        calc ({r i₀, r i₁} : Set (Fin 3 → ℂ)).toFinset.card
            = ({r i₀, r i₁} : Finset (Fin 3 → ℂ)).card := by congr 1; ext x; simp
          _ ≤ 2 := Finset.card_le_two
      exact (finrank_span_le_card (R := ℂ) ({r i₀, r i₁} : Set _)).trans hcard
    omega
  rcases hex2 with ⟨i₂, hi₂⟩
  have hli_r : LinearIndependent ℂ ![r i₀, r i₁, r i₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • r i₀ + g 1 • r i₁ + g 2 • r i₂ = 0 := by
      simpa [Fin.sum_univ_three] using hg
    have hg2 : g 2 = 0 := by
      by_contra h2
      apply hi₂
      have heq : r i₂ = (-(g 0 / g 2)) • r i₀ + (-(g 1 / g 2)) • r i₁ := by
        funext k
        have hk := congrFun hg' k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
        field_simp [h2]
        linear_combination hk
      rw [heq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    rw [hg2, zero_smul, add_zero] at hg'
    have hg1 : g 1 = 0 := by
      by_contra h1'
      apply hi₁
      have heq : r i₁ = (-(g 0 / g 1)) • r i₀ := by
        funext k
        have hk := congrFun hg' k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
        field_simp [h1']
        linear_combination hk
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    rw [hg1, zero_smul, add_zero] at hg'
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hg').resolve_right hi₀
    intro k; fin_cases k <;> assumption
  let idx : Fin 3 → Fin d := ![i₀, i₁, i₂]
  let Q : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun j k => (b k).1 (idx j) (idx j)
  have hker_QT : LinearMap.ker Qᵀ.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hsum : ∑ j : Fin 3, c j • ![r i₀, r i₁, r i₂] j = 0 := by
      funext k
      have hk := congrFun hc k
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Q, Matrix.of_apply, Pi.zero_apply] at hk
      rw [Fin.sum_univ_three] at hk
      simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      change c 0 * (b k).1 i₀ i₀ + c 1 * (b k).1 i₁ i₁ + c 2 * (b k).1 i₂ i₂ = 0
      change (b k).1 i₀ i₀ * c 0 + (b k).1 i₁ i₁ * c 1 + (b k).1 i₂ i₂ * c 2 = 0 at hk
      linear_combination hk
    funext j
    exact (Fintype.linearIndependent_iff.mp hli_r) c hsum j
  have hQ_rank : Q.rank = 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker Qᵀ.mulVecLin
    rw [hker_QT, finrank_bot, add_zero, Module.finrank_fin_fun] at h
    rw [← Matrix.rank_transpose]
    exact h
  have hker_Q : LinearMap.ker Q.mulVecLin = ⊥ := by
    have h := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
    change Q.rank + Module.finrank ℂ (LinearMap.ker Q.mulVecLin) =
      Module.finrank ℂ (Fin 3 → ℂ) at h
    rw [hQ_rank, Module.finrank_fin_fun] at h
    have hfin0 : Module.finrank ℂ (LinearMap.ker Q.mulVecLin) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hfin0
  let evLin : L →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun A j => A.1 (idx j) (idx j)
      map_add' := fun A B => by funext j; rfl
      map_smul' := fun c A => by funext j; rfl }
  have hev_inj : Function.Injective evLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro A hA
    rw [LinearMap.mem_ker] at hA
    let c : Fin 3 → ℂ := b.repr A
    have hA_repr : A = ∑ k : Fin 3, c k • b k := (b.sum_repr A).symm
    have hQc : Q.mulVecLin c = 0 := by
      funext j
      have hj := congrFun hA j
      have hval := congrArg (fun u : L => u.1 (idx j) (idx j)) hA_repr
      simp only [Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul] at hval
      simp only [evLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hj
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Q, Matrix.of_apply,
        Pi.zero_apply]
      rw [← hj, hval]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hc_mem : c ∈ LinearMap.ker Q.mulVecLin := by
      rw [LinearMap.mem_ker]; exact hQc
    rw [hker_Q, Submodule.mem_bot] at hc_mem
    rw [hA_repr, hc_mem]
    simp
  have hdim_eq : Module.finrank ℂ L = Module.finrank ℂ (Fin 3 → ℂ) := by
    rw [hdim, Module.finrank_fin_fun]
  exact ⟨idx, evLin.linearEquivOfInjective hev_inj hdim_eq, fun _ _ => rfl⟩

/-- Every 3-dimensional unital `*-subalgebra` of diagonal `d × d` matrices is spanned by
3 mutually orthogonal Hermitian projections summing to `1`. -/
private lemma exists_minimal_projections_three {d : ℕ}
    (L : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hdim : Module.finrank ℂ L = 3)
    (h1 : (1 : Matrix (Fin d) (Fin d) ℂ) ∈ L)
    (hmul : ∀ A ∈ L, ∀ B ∈ L, A * B ∈ L)
    (hadj : ∀ A ∈ L, Aᴴ ∈ L)
    (hdiag : ∀ A ∈ L, ∀ i j : Fin d, i ≠ j → A i j = 0) :
    ∃ (idx : Fin 3 → Fin d) (E : Fin 3 → Matrix (Fin d) (Fin d) ℂ),
      (∀ k, E k ∈ L) ∧
      (∀ k, (E k)ᴴ = E k) ∧
      (∀ k, E k * E k = E k) ∧
      (∀ j k, j ≠ k → E j * E k = 0) ∧
      (∑ k : Fin 3, E k = 1) ∧
      (∀ A ∈ L, A = ∑ k : Fin 3, A (idx k) (idx k) • E k) := by
  obtain ⟨idx, ev, hev⟩ := exists_three_diag_eval_indices L hdim hdiag
  let E : Fin 3 → Matrix (Fin d) (Fin d) ℂ := fun k => (ev.symm (Pi.single k 1)).1
  have hE_mem : ∀ k : Fin 3, E k ∈ L := fun k => (ev.symm (Pi.single k 1)).2
  have hE_ev : ∀ k m : Fin 3, E k (idx m) (idx m) = (Pi.single k (1 : ℂ) : Fin 3 → ℂ) m :=
    fun k m => by
      have h := congrFun (ev.apply_symm_apply (Pi.single k (1 : ℂ))) m
      simpa [E, hev] using h
  have hmul_diag : ∀ A ∈ L, ∀ B ∈ L, ∀ i : Fin d, (A * B) i i = A i i * B i i := by
    intro A hA B _ i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · intro x _ hxi
      rw [hdiag A hA i x hxi.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have heq_of_ev : ∀ A ∈ L, ∀ B ∈ L, (∀ m : Fin 3, A (idx m) (idx m) = B (idx m) (idx m)) → A = B := by
    intro A hA B hB h
    have hsub : (⟨A, hA⟩ : L) = ⟨B, hB⟩ :=
      ev.injective (by funext m; rw [hev, hev]; exact h m)
    exact congrArg Subtype.val hsub
  refine ⟨idx, E, hE_mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    apply heq_of_ev _ (hadj _ (hE_mem k)) _ (hE_mem k)
    intro m
    simp only [Matrix.conjTranspose_apply, hE_ev k m]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [Pi.single_eq_of_ne hmk]
  · intro k
    apply heq_of_ev _ (hmul _ (hE_mem k) _ (hE_mem k)) _ (hE_mem k)
    intro m
    rw [hmul_diag _ (hE_mem k) _ (hE_mem k), hE_ev k m]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [Pi.single_eq_of_ne hmk]
  · intro j k hjk
    apply heq_of_ev _ (hmul _ (hE_mem j) _ (hE_mem k)) 0 (Submodule.zero_mem L)
    intro m
    rw [hmul_diag _ (hE_mem j) _ (hE_mem k), hE_ev j m, hE_ev k m, Matrix.zero_apply]
    by_cases hmj : m = j
    · subst hmj; simp [Pi.single_eq_of_ne hjk]
    · simp [Pi.single_eq_of_ne hmj]
  · apply heq_of_ev _ (Submodule.sum_mem L fun k _ => hE_mem k) 1 h1
    intro m
    simp only [Matrix.sum_apply, hE_ev, Matrix.one_apply_eq]
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [Pi.single_eq_of_ne (Ne.symm hkm)]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  · intro A hA
    apply heq_of_ev A hA _ (Submodule.sum_mem L fun k _ => Submodule.smul_mem L _ (hE_mem k))
    intro m
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hE_ev]
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [Pi.single_eq_of_ne (Ne.symm hkm)]
    · intro hm; exact absurd (Finset.mem_univ m) hm

/-- A linear combination of 3 mutually orthogonal Hermitian projections summing to `1` with
unit-modulus scalar coefficients is unitary. -/
private lemma isUnitary_sum_smul_projections {d : ℕ}
    (E : Fin 3 → Matrix (Fin d) (Fin d) ℂ)
    (hEh : ∀ k, (E k)ᴴ = E k)
    (hE2 : ∀ k, E k * E k = E k)
    (hEorth : ∀ j k, j ≠ k → E j * E k = 0)
    (hEsum : ∑ k : Fin 3, E k = 1)
    (u : Fin 3 → ℂ) (hu : ∀ k, star (u k) * u k = 1) :
    IsUnitary (∑ k : Fin 3, u k • E k) := by
  apply isUnitary_of_conjTranspose_mul_eq_one
  calc (∑ j : Fin 3, u j • E j)ᴴ * (∑ k : Fin 3, u k • E k)
      = ∑ j : Fin 3, ∑ k : Fin 3, (star (u j) * u k) • (E j * E k) := by
          simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hEh]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ∑ j : Fin 3, E j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · rw [hu j, one_smul, hE2 j]
          · intro k _ hkj; rw [hEorth j k hkj.symm, smul_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
    _ = 1 := hEsum

/-! ### Section 3: Correlation Matrix Factorization and Equal Entrywise Column-Modulus Rotation -/

/-- Any `3 × 3` Hermitian positive semidefinite matrix `G` with unit diagonal factors as
`G = C * Cᴴ` where every column of `C` has constant entrywise modulus. -/
private lemma exists_gram_factor_equal_col_norms
    (G : Matrix (Fin 3) (Fin 3) ℂ)
    (hGh : G.IsHermitian)
    (hGpsd : ∀ v : Fin 3 → ℂ, 0 ≤ (dotProduct (star v) (G.mulVec v)).re)
    (hGdiag : ∀ k : Fin 3, G k k = 1) :
    ∃ C : Matrix (Fin 3) (Fin 3) ℂ,
      C * Cᴴ = G ∧
      ∀ k m : Fin 3, Complex.normSq (C k m) = Complex.normSq (C 0 m) := by
  let Q : Matrix (Fin 3) (Fin 3) ℂ := (hGh.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
  let lam : Fin 3 → ℝ := hGh.eigenvalues
  have hG_spec : G = Q * Matrix.diagonal (fun m => (lam m : ℂ)) * Qᴴ := by
    have hspec := hGh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
    exact hspec
  have hlam_nonneg : ∀ m : Fin 3, 0 ≤ lam m := fun m => by
    have heq := hGh.eigenvalues_eq m
    have hnonneg := hGpsd ⇑(hGh.eigenvectorBasis m)
    simpa only [lam, RCLike.re_to_complex] using heq.symm ▸ hnonneg
  let B : Matrix (Fin 3) (Fin 3) ℂ := Q * Matrix.diagonal (fun m => (Real.sqrt (lam m) : ℂ))
  have hBB : B * Bᴴ = G := by
    have hdiag_adj :
        (Matrix.diagonal (fun m : Fin 3 => (Real.sqrt (lam m) : ℂ)))ᴴ =
          Matrix.diagonal (fun m : Fin 3 => (Real.sqrt (lam m) : ℂ)) := by
      rw [conjTranspose_diagonal_local]
      congr 1
      funext m
      rw [Complex.star_def, Complex.conj_ofReal]
    calc B * Bᴴ
        = Q * (Matrix.diagonal (fun m => (Real.sqrt (lam m) : ℂ)) *
            Matrix.diagonal (fun m => (Real.sqrt (lam m) : ℂ))) * Qᴴ := by
            simp only [B, Matrix.conjTranspose_mul, hdiag_adj, Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun m => (lam m : ℂ)) * Qᴴ := by
            have hdiag_eq :
                (fun m : Fin 3 => (Real.sqrt (lam m) : ℂ) * (Real.sqrt (lam m) : ℂ)) =
                  fun m => (lam m : ℂ) := by
              funext m
              exact_mod_cast Real.mul_self_sqrt (hlam_nonneg m)
            rw [Matrix.diagonal_mul_diagonal, hdiag_eq]
      _ = G := hG_spec.symm
  -- Rank-one matrices M k = (star (row_k B)) ⊗ (row_k B)
  let M : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
    fun k => Matrix.vecMulVec (fun p => star (B k p)) (fun p => B k p)
  have hM_tr : ∀ k : Fin 3, (M k).trace = 1 := fun k => by
    have hBB_kk : (B * Bᴴ) k k = 1 := by rw [hBB, hGdiag k]
    simp only [Matrix.trace, Matrix.diag, M, Matrix.vecMulVec_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hBB_kk
    simpa only [mul_comm] using hBB_kk
  have hM_quad : ∀ (Z : Matrix (Fin 3) (Fin 3) ℂ) (k m : Fin 3),
      (Zᴴ * M k * Z) m m = (Complex.normSq ((B * Z) k m) : ℂ) := by
    intro Z k m
    rw [← star_mul_self_eq_normSq]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.vecMulVec_apply,
      star_sum, star_mul']
    calc ∑ q : Fin 3, (∑ p : Fin 3, star (Z p m) * (star (B k p) * B k q)) * Z q m
        = ∑ q : Fin 3, ∑ p : Fin 3, (star (B k p) * star (Z p m)) * (B k q * Z q m) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ p : Fin 3, ∑ q : Fin 3, (star (B k p) * star (Z p m)) * (B k q * Z q m) :=
            Finset.sum_comm
      _ = (∑ p : Fin 3, star (B k p) * star (Z p m)) * (∑ q : Fin 3, B k q * Z q m) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum ..).symm
  let T : Matrix (Fin 3) (Fin 3) ℂ := (M 0 - M 2) + Complex.I • (M 1 - M 2)
  have hT_tr : T.trace = 0 := by
    simp only [T, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, hM_tr,
      sub_self, smul_zero, add_zero]
  obtain ⟨Z, hZ, hZ_diag⟩ := exists_unitary_zero_diag_of_trace_zero T hT_tr
  let C : Matrix (Fin 3) (Fin 3) ℂ := B * Z
  have hCC : C * Cᴴ = G := by
    calc C * Cᴴ = B * (Z * Zᴴ) * Bᴴ := by simp [C, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = B * Bᴴ := by rw [hZ.1, Matrix.mul_one]
      _ = G := hBB
  have hC_norm : ∀ k m : Fin 3, Complex.normSq (C k m) = Complex.normSq (C 0 m) := by
    intro k m
    have hm := hZ_diag m
    have hexpand :
        (((Complex.normSq (C 0 m) - Complex.normSq (C 2 m) : ℝ) : ℂ)) +
          Complex.I * (((Complex.normSq (C 1 m) - Complex.normSq (C 2 m) : ℝ) : ℂ)) = 0 := by
      have hT_conj :
          Zᴴ * T * Z =
            (Zᴴ * M 0 * Z - Zᴴ * M 2 * Z) + Complex.I • (Zᴴ * M 1 * Z - Zᴴ * M 2 * Z) := by
        simp only [T, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul]
      rw [hT_conj] at hm
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        hM_quad Z] at hm
      simpa [C] using hm
    have hre : Complex.normSq (C 0 m) - Complex.normSq (C 2 m) = 0 := by
      have h := congrArg Complex.re hexpand
      simpa using h
    have him : Complex.normSq (C 1 m) - Complex.normSq (C 2 m) = 0 := by
      have h := congrArg Complex.im hexpand
      simpa using h
    fin_cases k
    · rfl
    · change Complex.normSq (C 1 m) = Complex.normSq (C 0 m); linarith
    · change Complex.normSq (C 2 m) = Complex.normSq (C 0 m); linarith
  exact ⟨C, hCC, hC_norm⟩

/-! ### Section 4: Diagonal Channel Reduction and Theorem 2 -/

/-- A mixed-unitary channel whose Kraus subspace is a 3-dimensional unital `*-subalgebra` of
diagonal matrices admits a mixed-unitary decomposition of length at most `3`. -/
private lemma exists_decomp_le_three_of_diagonal_alg {d M₀ : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (w : Fin M₀ → ℝ) (V : Fin M₀ → Matrix (Fin d) (Fin d) ℂ)
    (hw_pos : ∀ a, 0 < w a) (hw_sum : ∑ a : Fin M₀, w a = 1)
    (hV : ∀ a, IsUnitary (V a))
    (hΦ : ∀ X, Φ X = ∑ a : Fin M₀, (w a : ℂ) • (V a * X * (V a)ᴴ))
    (hdim : Module.finrank ℂ (krausSubspace Φ) = 3)
    (h1 : (1 : Matrix (Fin d) (Fin d) ℂ) ∈ krausSubspace Φ)
    (hmul : ∀ A ∈ krausSubspace Φ, ∀ B ∈ krausSubspace Φ, A * B ∈ krausSubspace Φ)
    (hadj : ∀ A ∈ krausSubspace Φ, Aᴴ ∈ krausSubspace Φ)
    (hdiag : ∀ A ∈ krausSubspace Φ, ∀ i j : Fin d, i ≠ j → A i j = 0) :
    ∃ K : ℕ, K ≤ 3 ∧ HasMixedUnitaryDecomp Φ K := by
  classical
  obtain ⟨idx, E, _, hEh, hE2, hEorth, hEsum, hErepr⟩ :=
    exists_minimal_projections_three (krausSubspace Φ) hdim h1 hmul hadj hdiag
  have hV_mem : ∀ a : Fin M₀, V a ∈ krausSubspace Φ := fun a => by
    rw [krausSubspace_eq_span_range hw_pos hΦ]
    exact Submodule.subset_span ⟨a, rfl⟩
  let c : Fin M₀ → Fin 3 → ℂ := fun a k => V a (idx k) (idx k)
  have hV_repr : ∀ a : Fin M₀, V a = ∑ k : Fin 3, c a k • E k :=
    fun a => hErepr (V a) (hV_mem a)
  have hc_unit : ∀ a : Fin M₀, ∀ k : Fin 3, c a k * star (c a k) = 1 := by
    intro a k
    have h1_kk := congrFun (congrFun (hV a).1 (idx k)) (idx k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1_kk
    rw [Finset.sum_eq_single (idx k)] at h1_kk
    · exact h1_kk
    · intro x _ hx
      rw [hdiag (V a) (hV_mem a) (idx k) x hx.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ (idx k)) hi
  let G : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun j k => ∑ a : Fin M₀, (w a : ℂ) * (c a j * star (c a k))
  have hGh : G.IsHermitian := by
    have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by
      rw [Complex.star_def, Complex.conj_ofReal]
    ext j k
    simp only [Matrix.conjTranspose_apply, G, Matrix.of_apply, star_sum, star_mul', star_star,
      hstar_real]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hGdiag : ∀ k : Fin 3, G k k = 1 := fun k => by
    simp only [G, Matrix.of_apply, hc_unit _ k, mul_one]
    exact_mod_cast hw_sum
  have hGpsd : ∀ v : Fin 3 → ℂ, 0 ≤ (dotProduct (star v) (G.mulVec v)).re := by
    intro v
    have hquad :
        dotProduct (star v) (G.mulVec v) =
          ∑ a : Fin M₀,
            ((w a * Complex.normSq (∑ j : Fin 3, star (v j) * c a j) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, G, Matrix.of_apply]
      calc ∑ j : Fin 3, star (v j) * ∑ k : Fin 3,
              (∑ a : Fin M₀, (w a : ℂ) * (c a j * star (c a k))) * v k
          = ∑ j : Fin 3, ∑ k : Fin 3, ∑ a : Fin M₀,
              (w a : ℂ) * ((star (v j) * c a j) * (v k * star (c a k))) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ a : Fin M₀, ∑ j : Fin 3, ∑ k : Fin 3,
              (w a : ℂ) * ((star (v j) * c a j) * (v k * star (c a k))) := by
              calc ∑ j, ∑ k, ∑ a, _ = ∑ j, ∑ a, ∑ k, _ :=
                    Finset.sum_congr rfl fun j _ => Finset.sum_comm
                _ = ∑ a, ∑ j, ∑ k, _ := Finset.sum_comm
        _ = ∑ a : Fin M₀, (w a : ℂ) *
              ((∑ j : Fin 3, star (v j) * c a j) * star (∑ k : Fin 3, star (v k) * c a k)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [star_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by
                simp only [star_mul', star_star]
        _ = ∑ a : Fin M₀,
              ((w a * Complex.normSq (∑ j : Fin 3, star (v j) * c a j) : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun a _ => by
                rw [mul_star_self_eq_normSq, Complex.ofReal_mul]
    rw [hquad, Complex.re_sum]
    refine Finset.sum_nonneg fun a _ => ?_
    rw [Complex.ofReal_re]
    exact mul_nonneg (le_of_lt (hw_pos a)) (Complex.normSq_nonneg _)
  have hΦ_G : ∀ X : Matrix (Fin d) (Fin d) ℂ,
      Φ X = ∑ j : Fin 3, ∑ k : Fin 3, G j k • (E j * X * (E k)ᴴ) := by
    intro X
    rw [hΦ X]
    calc ∑ a : Fin M₀, (w a : ℂ) • (V a * X * (V a)ᴴ)
        = ∑ a : Fin M₀, (w a : ℂ) •
            ((∑ j : Fin 3, c a j • E j) * X * (∑ k : Fin 3, c a k • E k)ᴴ) := by
            refine Finset.sum_congr rfl fun a _ => by rw [hV_repr a]
      _ = ∑ a : Fin M₀, ∑ j : Fin 3, ∑ k : Fin 3,
            ((w a : ℂ) * (c a j * star (c a k))) • (E j * X * (E k)ᴴ) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
              Finset.mul_sum, Finset.smul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
            congr 1; ring
      _ = ∑ j : Fin 3, ∑ k : Fin 3, ∑ a : Fin M₀,
            ((w a : ℂ) * (c a j * star (c a k))) • (E j * X * (E k)ᴴ) := by
            calc ∑ a, ∑ j, ∑ k, _ = ∑ j, ∑ a, ∑ k, _ := Finset.sum_comm
              _ = ∑ j, ∑ k, ∑ a, _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j : Fin 3, ∑ k : Fin 3, G j k • (E j * X * (E k)ᴴ) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_smul]
            rfl
  obtain ⟨C, hCC, hC_norm⟩ := exists_gram_factor_equal_col_norms G hGh hGpsd hGdiag
  let p : Fin 3 → ℝ := fun m => Complex.normSq (C 0 m)
  have hp_nonneg : ∀ m : Fin 3, 0 ≤ p m := fun m => Complex.normSq_nonneg _
  have hp_sum : ∑ m : Fin 3, p m = 1 := by
    have h00 : (C * Cᴴ) 0 0 = 1 := by rw [hCC, hGdiag 0]
    have h00' : (C * Cᴴ) 0 0 = ((∑ m : Fin 3, p m : ℝ) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum, p]
      refine Finset.sum_congr rfl fun m _ => mul_star_self_eq_normSq (C 0 m)
    rw [h00'] at h00
    exact_mod_cast h00
  let S : Finset (Fin 3) := Finset.univ.filter fun m => 0 < p m
  have hS_le : S.card ≤ 3 := by
    calc S.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_filter_le _ _
      _ = 3 := Fintype.card_fin 3
  have hp_zero : ∀ m : Fin 3, m ∉ S → p m = 0 := fun m hm =>
    le_antisymm (not_lt.mp (by simpa [S] using hm)) (hp_nonneg m)
  have hC_zero : ∀ j m : Fin 3, m ∉ S → C j m = 0 := fun j m hm =>
    Complex.normSq_eq_zero.mp ((hC_norm j m).trans (hp_zero m hm))
  let K : ℕ := S.card
  let eS : Fin K ≃ { m : Fin 3 // m ∈ S } := (Finset.equivFin S).symm
  let w' : Fin K → ℝ := fun a => p (eS a).1
  have hw'_pos : ∀ a : Fin K, 0 < w' a := fun a => (Finset.mem_filter.mp (eS a).2).2
  have hw'_sum : ∑ a : Fin K, w' a = 1 := by
    rw [← hp_sum]
    calc ∑ a : Fin K, p (eS a).1
        = ∑ m : { m : Fin 3 // m ∈ S }, p m.1 := Fintype.sum_equiv eS _ _ (fun _ => rfl)
      _ = ∑ m ∈ S, p m := Finset.sum_coe_sort S p
      _ = ∑ m : Fin 3, p m := Finset.sum_subset (Finset.subset_univ S) (fun m _ hm => hp_zero m hm)
  let u : Fin K → Fin 3 → ℂ := fun a k => C k (eS a).1 / (Real.sqrt (w' a) : ℂ)
  let W_u : Fin K → Matrix (Fin d) (Fin d) ℂ := fun a => ∑ k : Fin 3, u a k • E k
  have hsqrt_sq : ∀ a : Fin K,
      (Real.sqrt (w' a) : ℂ) * (Real.sqrt (w' a) : ℂ) = (w' a : ℂ) := fun a => by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt (hw'_pos a))
  have hsqrt_ne : ∀ a : Fin K, (Real.sqrt (w' a) : ℂ) ≠ 0 := fun a =>
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hw'_pos a)))
  have hW_u_unit : ∀ a : Fin K, IsUnitary (W_u a) := fun a => by
    refine isUnitary_sum_smul_projections E hEh hE2 hEorth hEsum (u a) fun k => ?_
    have hstar_s : star (Real.sqrt (w' a) : ℂ) = (Real.sqrt (w' a) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hnorm : star (C k (eS a).1) * C k (eS a).1 = (w' a : ℂ) := by
      rw [star_mul_self_eq_normSq, hC_norm k (eS a).1]
    have hw_ne : (w' a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hw'_pos a))
    simp only [u, star_div₀, hstar_s]
    calc (star (C k (eS a).1) / (Real.sqrt (w' a) : ℂ)) * (C k (eS a).1 / (Real.sqrt (w' a) : ℂ))
        = (star (C k (eS a).1) * C k (eS a).1) /
            ((Real.sqrt (w' a) : ℂ) * (Real.sqrt (w' a) : ℂ)) := by ring
      _ = (w' a : ℂ) / (w' a : ℂ) := by rw [hnorm, hsqrt_sq a]
      _ = 1 := div_self hw_ne
  refine ⟨K, hS_le, w', W_u, hw'_pos, hw'_sum, hW_u_unit, ?_⟩
  intro X
  rw [hΦ_G X]
  have hterm : ∀ a : Fin K, ∀ j k : Fin 3,
      (w' a : ℂ) * (u a j * star (u a k)) = C j (eS a).1 * star (C k (eS a).1) := by
    intro a j k
    have hstar_s : star (Real.sqrt (w' a) : ℂ) = (Real.sqrt (w' a) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hs := hsqrt_ne a
    simp only [u, star_div₀, hstar_s]
    calc (w' a : ℂ) * (C j (eS a).1 / (Real.sqrt (w' a) : ℂ) *
            (star (C k (eS a).1) / (Real.sqrt (w' a) : ℂ)))
        = ((Real.sqrt (w' a) : ℂ) * (Real.sqrt (w' a) : ℂ)) *
            (C j (eS a).1 / (Real.sqrt (w' a) : ℂ) *
              (star (C k (eS a).1) / (Real.sqrt (w' a) : ℂ))) := by rw [hsqrt_sq a]
      _ = C j (eS a).1 * star (C k (eS a).1) := by field_simp [hs]
  symm
  calc ∑ a : Fin K, (w' a : ℂ) • (W_u a * X * (W_u a)ᴴ)
      = ∑ a : Fin K, ∑ j : Fin 3, ∑ k : Fin 3,
          ((w' a : ℂ) * (u a j * star (u a k))) • (E j * X * (E k)ᴴ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [W_u, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
            Finset.mul_sum, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          congr 1; ring
    _ = ∑ j : Fin 3, ∑ k : Fin 3,
          (∑ a : Fin K, (w' a : ℂ) * (u a j * star (u a k))) • (E j * X * (E k)ᴴ) := by
          calc ∑ a, ∑ j, ∑ k, _ = ∑ j, ∑ a, ∑ k, _ := Finset.sum_comm
            _ = ∑ j, ∑ k, ∑ a, _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm
            _ = ∑ j, ∑ k, (∑ a, _) • _ :=
                  Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
                    (Finset.sum_smul ..).symm
    _ = ∑ j : Fin 3, ∑ k : Fin 3, G j k • (E j * X * (E k)ᴴ) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          congr 1
          calc ∑ a : Fin K, (w' a : ℂ) * (u a j * star (u a k))
              = ∑ a : Fin K, C j (eS a).1 * star (C k (eS a).1) :=
                  Finset.sum_congr rfl fun a _ => hterm a j k
            _ = ∑ m : { m : Fin 3 // m ∈ S }, C j m.1 * star (C k m.1) :=
                  Fintype.sum_equiv eS _ _ (fun _ => rfl)
            _ = ∑ m ∈ S, C j m * star (C k m) :=
                  Finset.sum_coe_sort S (fun m => C j m * star (C k m))
            _ = ∑ m : Fin 3, C j m * star (C k m) :=
                  Finset.sum_subset (Finset.subset_univ S)
                    (fun m _ hm => by rw [hC_zero j m hm, zero_mul])
            _ = (C * Cᴴ) j k := by simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
            _ = G j k := by rw [hCC]

/-- Theorem 2 (Girard et al., arXiv:2003.14405, Theorem 5 at `r = 3` — proved unconditionally):
Every mixed-unitary channel `Φ` on `M_d(ℂ)` with Choi rank `3` and operator-system
dimension `3` has exact mixed-unitary rank `3`. -/
theorem choi_rank_three_opSys_dim_three
    {d : ℕ} (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hmu : IsMixedUnitaryChannel Φ)
    (hr : choiRank Φ = 3)
    (hs : operatorSystemDim Φ = 3) :
    IsMixedUnitaryRank Φ 3 := by
  refine ⟨?_, fun M hM => hr ▸ choiRank_le_length hM⟩
  -- Step 1: Normalize Φ via left unitary multiplication so 1 ∈ L := krausSubspace Φ'
  rcases exists_normalized_decomp hmu with
    ⟨U₀, _, h1_mem, hcr_eq, hos_eq, hdec_iff, M₀, w, U, hw_pos, hw_sum, hU, h1_in_U, hΦ'⟩
  let Φ' := leftMulChannel U₀ Φ
  have hdec' : HasMixedUnitaryDecomp Φ' M₀ := ⟨w, U, hw_pos, hw_sum, hU, hΦ'⟩
  have hL_span : krausSubspace Φ' = Submodule.span ℂ (Set.range U) :=
    krausSubspace_eq_span_range hw_pos hΦ'
  have hL_dim : Module.finrank ℂ (krausSubspace Φ') = 3 := by
    rw [← choiRank_eq_finrank_krausSubspace hdec', hcr_eq, hr]
  have hL_le_S : krausSubspace Φ' ≤ operatorSystem Φ' := fun Y hY =>
    Submodule.subset_span ⟨1, h1_mem, Y, hY, by simp⟩
  have hS_dim : Module.finrank ℂ (operatorSystem Φ') = 3 := by
    change operatorSystemDim Φ' = 3
    rw [hos_eq, hs]
  have hL_eq_S : krausSubspace Φ' = operatorSystem Φ' :=
    Submodule.eq_of_le_of_finrank_le hL_le_S (by omega)
  have hL_adj : ∀ A ∈ krausSubspace Φ', Aᴴ ∈ krausSubspace Φ' := fun A hA => by
    rw [hL_eq_S]
    exact Submodule.subset_span ⟨A, hA, 1, h1_mem, by simp⟩
  have hL_mul : ∀ A ∈ krausSubspace Φ', ∀ B ∈ krausSubspace Φ', A * B ∈ krausSubspace Φ' := by
    intro A hA B hB
    rw [hL_eq_S]
    exact Submodule.subset_span ⟨Aᴴ, hL_adj A hA, B, hB, by simp⟩
  -- Step 2: Unitary basis {1, U₁, U₂} of L, and commutativity U₁ * U₂ = U₂ * U₁
  obtain ⟨U₁, U₂, hU₁, hU₂, hli, hbasis_span⟩ :=
    exists_unitary_basis_three hU h1_in_U (hL_span ▸ hL_dim)
  rw [← hL_span] at hbasis_span
  have hcomm : U₁ * U₂ = U₂ * U₁ :=
    unitary_basis_commute_of_three_dim_alg (krausSubspace Φ') hL_dim h1_mem hL_mul
      U₁ U₂ hU₁ hU₂ hli hbasis_span
  -- Step 3: Simultaneously diagonalize U₁, U₂ and conjugate Φ' to Φ''
  obtain ⟨W, μ, ν, hW, _, _, hW_U₁, hW_U₂⟩ :=
    exists_unitary_simul_diag_two U₁ U₂ hU₁ hU₂ hcomm
  let Φ'' := conjChannel W Φ'
  let V : Fin M₀ → Matrix (Fin d) (Fin d) ℂ := fun a => Wᴴ * U a * W
  have hV : ∀ a : Fin M₀, IsUnitary (V a) :=
    fun a => (hW.conjTranspose.mul (hU a)).mul hW
  have hΦ'' : ∀ X, Φ'' X = ∑ a : Fin M₀, (w a : ℂ) • (V a * X * (V a)ᴴ) := by
    intro X
    simp only [Φ'', Φ', conjChannel, hΦ' (W * X * Wᴴ), Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [V, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hL''_map :
      krausSubspace Φ'' = (krausSubspace Φ').map (conjLinEquiv W hW : _ →ₗ[ℂ] _) :=
    krausSubspace_conjChannel hW hdec'
  have hL''_dim : Module.finrank ℂ (krausSubspace Φ'') = 3 := by
    rw [hL''_map, LinearEquiv.finrank_map_eq, hL_dim]
  have hL''_1 : (1 : Matrix (Fin d) (Fin d) ℂ) ∈ krausSubspace Φ'' := by
    rw [hL''_map]
    refine ⟨1, h1_mem, ?_⟩
    simp [conjLinEquiv, hW.2]
  have hL''_mul :
      ∀ A ∈ krausSubspace Φ'', ∀ B ∈ krausSubspace Φ'', A * B ∈ krausSubspace Φ'' := by
    rw [hL''_map]
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    refine ⟨X * Y, hL_mul X hX Y hY, ?_⟩
    simp only [conjLinEquiv, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᴴ, hW.1, Matrix.one_mul]
  have hL''_adj : ∀ A ∈ krausSubspace Φ'', Aᴴ ∈ krausSubspace Φ'' := by
    rw [hL''_map]
    rintro _ ⟨X, hX, rfl⟩
    refine ⟨Xᴴ, hL_adj X hX, ?_⟩
    simp [conjLinEquiv, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hL''_diag : ∀ A ∈ krausSubspace Φ'', ∀ i j : Fin d, i ≠ j → A i j = 0 := by
    let diagSub : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) :=
      { carrier := { A | ∀ i j : Fin d, i ≠ j → A i j = 0 }
        add_mem' := fun {A B} hA hB i j hij => by simp [hA i j hij, hB i j hij]
        zero_mem' := fun i j _ => rfl
        smul_mem' := fun c {A} hA i j hij => by simp [hA i j hij] }
    have hle : krausSubspace Φ'' ≤ diagSub := by
      rw [hL''_map, ← hbasis_span, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨A, hA, rfl⟩ i j hij
      rcases hA with hA | hA | hA
      · rw [hA]
        change (Wᴴ * (1 : Matrix (Fin d) (Fin d) ℂ) * W) i j = 0
        rw [Matrix.mul_one, hW.2, Matrix.one_apply_ne hij]
      · rw [hA]
        change (Wᴴ * U₁ * W) i j = 0
        rw [hW_U₁, Matrix.diagonal_apply_ne _ hij]
      · rw [hA]
        change (Wᴴ * U₂ * W) i j = 0
        rw [hW_U₂, Matrix.diagonal_apply_ne _ hij]
    exact fun A hA => hle hA
  -- Step 4: Diagonal reduction yields length K ≤ 3, hence K = 3
  obtain ⟨K, hK_le, hdec''⟩ := exists_decomp_le_three_of_diagonal_alg Φ'' w V hw_pos hw_sum hV hΦ''
    hL''_dim hL''_1 hL''_mul hL''_adj hL''_diag
  have hdecK : HasMixedUnitaryDecomp Φ K :=
    (hdec_iff K).mp ((hasMixedUnitaryDecomp_conjChannel_iff hW).mp hdec'')
  have h3_le_K : 3 ≤ K := hr ▸ choiRank_le_length hdecK
  have hK_eq : K = 3 := by omega
  exact hK_eq ▸ hdecK

end MaximumMixedUnitaryRankChoiThree
