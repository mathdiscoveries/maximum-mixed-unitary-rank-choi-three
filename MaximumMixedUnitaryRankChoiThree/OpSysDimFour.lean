/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import MaximumMixedUnitaryRankChoiThree.ChannelBasics
public import MaximumMixedUnitaryRankChoiThree.SpectralTools
public import MaximumMixedUnitaryRankChoiThree.FenchelBunt
public import MaximumMixedUnitaryRankChoiThree.TorusLocus
public import MaximumMixedUnitaryRankChoiThree.OpSysDimFourNoncomm

/-!
# Critical Operator-System Dimension `s = 4` (Theorem 5: `N ≤ 5`)

Proves `choi_rank_three_opSys_dim_four_le_five` unconditionally in pure-kernel Lean 4:
every mixed-unitary channel `Φ` on `M_d(ℂ)` with `choiRank Φ = 3` and
`operatorSystemDim Φ = 4` admits a mixed-unitary decomposition of length at most `5`.

Proof structure:
1. Normalize `Φ` via `exists_normalized_decomp` so `1 ∈ L = krausSubspace Φ`, and extract
   a unitary basis `{1, U, V}` of `L`.
2. **Commutation dichotomy:**
   - If `U` or `V` has `≥ 3` distinct eigenvalues, call that one `U`, exchanging the two if
     needed. Then `{1, U, Uᴴ}` is linearly independent;
     either `V ∈ span {1, U, Uᴴ}` (immediate commutation) or `{1, U, Uᴴ, V}` spans the
     4D operator system `S`, yielding `(Uᴴ - α • 1) * V = D ∈ span {1, U, Uᴴ}` and hence
     `V` commutes with every eigenprojection `P_λ` of `U`, so `U * V = V * U`.
   - If both `U` and `V` have exact `2` distinct eigenvalues, `L = span {1, P, Q}` for
     orthogonal projections `P, Q`. If `P * Q ≠ Q * P`, `opSys_dim_four_noncomm_le_three`
     gives a decomposition of length `M ≤ 3 ≤ 5`; otherwise `U * V = V * U`.
3. **Commuting case (`U * V = V * U`):**
   - Simultaneously diagonalize `{1, U, V}` via `exists_unitary_simul_diag_two` and conjugate.
   - Choose 3 independent diagonal coordinates `idx : Fin 3 → Fin d` giving a diagonal basis
     `E : Fin 3 → M_d(ℂ)` of `L'`.
   - Identify the 4D real subspace `W_Q = span_ℝ {Q_i}` orthogonal to `ker Ψ` (`dim_ℝ = 5`)
     inside `hermSubmodule 3`, and pick a 4th independent rank-1 matrix `Q_{i₃}`.
   - Use `1 ∈ L'` to show every `Q_i` is an affine combination of `{Q_{idx 0}, Q_{idx 1}, Q_{idx 2}, Q_{i₃}}`.
   - Reorder and phase-rotate coordinates to parametrize the rank-one coefficient matrices of
     unitaries in `L'` by the torus locus `|a + b z + c w| = 1` (`a, b > 0, c ≥ 0`).
   - Apply `torus_modulus_locus_covered_by_five` (`≤ 5` path-connected pieces), map
     continuously into the 5D real affine space `ker Ψ ≃ Fin 5 → ℝ`, and invoke
     `fenchel_bunt_path_connected` (`n = 5`) to obtain a decomposition of length `≤ 5`.
-/

@[expose] public section

namespace MaximumMixedUnitaryRankChoiThree

open scoped BigOperators Matrix
open Finset

/-! ### Part 1: Commutation dichotomy from spectral multiplicity -/

/-- If a unitary `U` has at least `3` distinct eigenvalues, then `{1, U, Uᴴ}` is
`ℂ`-linearly independent. -/
private lemma linearIndependent_one_U_Uh_of_three_eigs {d : ℕ}
    {U W : Matrix (Fin d) (Fin d) ℂ} {μ : Fin d → ℂ}
    (hW : IsUnitary W) (hμ : ∀ i, ‖μ i‖ = 1)
    (hdiag : Wᴴ * U * W = Matrix.diagonal μ)
    (hcard : 3 ≤ (Finset.univ.image μ).card) :
    LinearIndependent ℂ ![ (1 : Matrix (Fin d) (Fin d) ℂ), U, Uᴴ ] := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : g 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + g 1 • U + g 2 • Uᴴ = 0 := by
    simpa [Fin.sum_univ_three] using hg
  have hdiag_h : Wᴴ * Uᴴ * W = Matrix.diagonal (fun i => star (μ i)) := by
    have h := congrArg Matrix.conjTranspose hdiag
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] at h
    rw [Matrix.mul_assoc, h]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hquad : ∀ α ∈ Finset.univ.image μ, g 1 * α ^ 2 + g 0 * α + g 2 = 0 := by
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨i, _, rfl⟩
    have hconj := congrArg (fun M => (Wᴴ * M * W) i i) hg'
    have h1 : Wᴴ * (1 : Matrix (Fin d) (Fin d) ℂ) * W = 1 := by
      rw [Matrix.mul_one, hW.2]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      h1, hdiag, hdiag_h, Matrix.mul_zero, Matrix.zero_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
      Matrix.zero_apply] at hconj
    have hnorm : μ i * star (μ i) = 1 := by
      rw [mul_star_self_eq_normSq, Complex.normSq_eq_norm_sq, hμ i]; norm_num
    linear_combination (μ i) * hconj - g 2 * hnorm
  have h2lt : 2 < (Finset.univ.image μ).card := by omega
  rcases Finset.two_lt_card.mp h2lt with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  have qa := hquad a ha
  have qb := hquad b hb
  have qc := hquad c hc
  have hba : g 1 * (b + a) + g 0 = 0 := by
    have hsub : (b - a) * (g 1 * (b + a) + g 0) = 0 := by linear_combination qb - qa
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hab))
  have hca : g 1 * (c + a) + g 0 = 0 := by
    have hsub : (c - a) * (g 1 * (c + a) + g 0) = 0 := by linear_combination qc - qa
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hac))
  have hg1 : g 1 = 0 := by
    have hsub : (c - b) * g 1 = 0 := by linear_combination hca - hba
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hbc))
  have hg0 : g 0 = 0 := by linear_combination hba - (b + a) * hg1
  have hg2 : g 2 = 0 := by linear_combination qa - a ^ 2 * hg1 - a * hg0
  intro k
  fin_cases k
  · exact hg0
  · exact hg1
  · exact hg2

/-- If `U` and `V` are unitaries, `U` has at least three distinct eigenvalues, `1`, `U` and `V`
belong to `krausSubspace Φ`, and `operatorSystemDim Φ = 4`, then `U` and `V` commute. -/
private lemma comm_of_three_distinct_eigs {d : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    {U V W : Matrix (Fin d) (Fin d) ℂ} {μ : Fin d → ℂ}
    (hU : IsUnitary U) (hV : IsUnitary V)
    (hW : IsUnitary W) (hμ : ∀ i, ‖μ i‖ = 1)
    (hdiag : Wᴴ * U * W = Matrix.diagonal μ)
    (hcard : 3 ≤ (Finset.univ.image μ).card)
    (h1L : (1 : Matrix (Fin d) (Fin d) ℂ) ∈ krausSubspace Φ)
    (hUL : U ∈ krausSubspace Φ) (hVL : V ∈ krausSubspace Φ)
    (hs : operatorSystemDim Φ = 4) :
    U * V = V * U := by
  classical
  have hli3 : LinearIndependent ℂ ![ (1 : Matrix (Fin d) (Fin d) ℂ), U, Uᴴ ] :=
    linearIndependent_one_U_Uh_of_three_eigs hW hμ hdiag hcard
  by_cases hV_mem : V ∈ Submodule.span ℂ (Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), U, Uᴴ ])
  · rw [Submodule.mem_span_range_iff_exists_fun] at hV_mem
    rcases hV_mem with ⟨c, hc⟩
    have hVeq : V = c 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + c 1 • U + c 2 • Uᴴ := by
      simpa [Fin.sum_univ_three] using hc.symm
    rw [hVeq]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hU.1, hU.2]
  · -- {1, U, Uᴴ, V} is linearly independent in operatorSystem Φ, hence spans it
    have hli4 : LinearIndependent ℂ ![ (1 : Matrix (Fin d) (Fin d) ℂ), U, Uᴴ, V ] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : g 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + g 1 • U + g 2 • Uᴴ + g 3 • V = 0 := by
        simpa [Fin.sum_univ_four] using hg
      have hg3 : g 3 = 0 := by
        by_contra h3
        apply hV_mem
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨![-(g 0 / g 3), -(g 1 / g 3), -(g 2 / g 3)], ?_⟩
        ext i j
        have h0 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hg'
        simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at h0 ⊢
        field_simp [h3]
        linear_combination -h0
      rw [hg3, zero_smul, add_zero] at hg'
      have h3 := Fintype.linearIndependent_iff.mp hli3 ![g 0, g 1, g 2]
        (by simpa [Fin.sum_univ_three] using hg')
      intro k
      fin_cases k
      · exact h3 0
      · exact h3 1
      · exact h3 2
      · exact hg3
    have hleS : Submodule.span ℂ (Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), U, Uᴴ, V ]) ≤
        operatorSystem Φ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨1, h1L, 1, h1L, by simp⟩
      · exact Submodule.subset_span ⟨1, h1L, U, hUL, by simp⟩
      · exact Submodule.subset_span ⟨U, hUL, 1, h1L, by simp⟩
      · exact Submodule.subset_span ⟨1, h1L, V, hVL, by simp⟩
    have hfin4 : Module.finrank ℂ
        (Submodule.span ℂ (Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), U, Uᴴ, V ])) = 4 := by
      rw [finrank_span_eq_card hli4, Fintype.card_fin]
    have heqS : Submodule.span ℂ (Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), U, Uᴴ, V ]) =
        operatorSystem Φ :=
      Submodule.eq_of_le_of_finrank_le hleS
        (by rw [hfin4]; exact le_of_eq (show Module.finrank ℂ (operatorSystem Φ) = 4 from hs))
    have hUhV_mem : Uᴴ * V ∈ Submodule.span ℂ (Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), U, Uᴴ, V ]) := by
      rw [heqS]
      exact Submodule.subset_span ⟨U, hUL, V, hVL, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hUhV_mem
    rcases hUhV_mem with ⟨d_c, hd_c⟩
    have hrel : Uᴴ * V = d_c 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + d_c 1 • U + d_c 2 • Uᴴ + d_c 3 • V := by
      simpa [Fin.sum_univ_four] using hd_c.symm
    let α : ℂ := d_c 3
    let S_eig : Finset ℂ := Finset.univ.image μ
    let P : ℂ → Matrix (Fin d) (Fin d) ℂ := unitaryEigenproj W μ
    have hP_ne : ∀ lam ∈ S_eig, P lam ≠ 0 := by
      intro lam hlam h0
      rcases Finset.mem_image.mp hlam with ⟨i₀, _, rfl⟩
      have h1 := congrArg (fun M => (Wᴴ * M * W) i₀ i₀) h0
      have hconj : Wᴴ * P (μ i₀) * W =
          Matrix.diagonal (fun i => if μ i = μ i₀ then (1 : ℂ) else 0) := by
        dsimp only [P, unitaryEigenproj]
        calc Wᴴ * (W * Matrix.diagonal (fun i => if μ i = μ i₀ then (1 : ℂ) else 0) * Wᴴ) * W
            = (Wᴴ * W) * Matrix.diagonal (fun i => if μ i = μ i₀ then (1 : ℂ) else 0) * (Wᴴ * W) := by
              simp [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => if μ i = μ i₀ then (1 : ℂ) else 0) := by
              rw [hW.2, Matrix.one_mul, Matrix.mul_one]
      rw [hconj] at h1
      simp at h1
    -- For every lam ∈ S_eig with star lam ≠ α, V commutes with P lam
    have hcomm_ne : ∀ lam ∈ S_eig, star lam ≠ α → V * P lam = P lam * V := by
      intro lam hlam hne
      have hmul := congrArg (fun M => P lam * M) hrel
      have hPU : P lam * U = lam • P lam := unitaryEigenproj_mul hW hdiag lam
      have hPUh : P lam * Uᴴ = star lam • P lam := unitaryEigenproj_mul_conjTranspose hW hdiag lam
      have hPV_eq : (star lam - α) • (P lam * V) =
          (d_c 0 + d_c 1 * lam + d_c 2 * star lam) • P lam := by
        have hlhs : P lam * (Uᴴ * V) = star lam • (P lam * V) := by
          rw [← Matrix.mul_assoc, hPUh, Matrix.smul_mul]
        have hrhs : P lam * (d_c 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + d_c 1 • U + d_c 2 • Uᴴ + α • V) =
            (d_c 0 + d_c 1 * lam + d_c 2 * star lam) • P lam + α • (P lam * V) := by
          simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hPU, hPUh, smul_smul, add_smul]
        rw [hlhs] at hmul
        change star lam • (P lam * V) = P lam * (d_c 0 • 1 + d_c 1 • U + d_c 2 • Uᴴ + α • V) at hmul
        rw [hrhs] at hmul
        ext i j
        have h0 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hmul
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h0 ⊢
        linear_combination h0
      have hsub_ne : star lam - α ≠ 0 := sub_ne_zero.mpr hne
      let γ : ℂ := (d_c 0 + d_c 1 * lam + d_c 2 * star lam) / (star lam - α)
      have hPV : P lam * V = γ • P lam := by
        have h1 := congrArg (fun M => (star lam - α)⁻¹ • M) hPV_eq
        simp only [smul_smul, inv_mul_cancel₀ hsub_ne, one_smul] at h1
        simpa [γ, div_eq_inv_mul] using h1
      have hVhP : Vᴴ * P lam = star γ • P lam := by
        have h1 := congrArg Matrix.conjTranspose hPV
        have hPh : (P lam)ᴴ = P lam := unitaryEigenproj_conjTranspose W μ lam
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hPh] using h1
      have hγ_norm : γ * star γ = 1 := by
        have hPsq : P lam = (γ * star γ) • P lam := by
          calc P lam = P lam * P lam := (unitaryEigenproj_mul_self hW μ lam).symm
            _ = P lam * (V * Vᴴ) * P lam := by rw [hV.1, Matrix.mul_one]
            _ = (P lam * V) * (Vᴴ * P lam) := by simp [Matrix.mul_assoc]
            _ = (γ • P lam) * (star γ • P lam) := by rw [hPV, hVhP]
            _ = (γ * star γ) • (P lam * P lam) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            _ = (γ * star γ) • P lam := by rw [unitaryEigenproj_mul_self hW μ lam]
        have hzero : (γ * star γ - 1) • P lam = 0 := by
          rw [sub_smul, one_smul, ← hPsq, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right (hP_ne lam hlam))
      have hVP : V * P lam = γ • P lam := by
        have h1 := congrArg (fun M => γ • (V * M)) hVhP
        simp only [← Matrix.mul_assoc, hV.1, Matrix.one_mul, Matrix.mul_smul, smul_smul,
          hγ_norm, one_smul] at h1
        exact h1.symm
      rw [hVP, hPV]
    -- Also commutes with the at-most-one remaining eigenprojection P (star α)
    have hcomm_all : ∀ lam ∈ S_eig, V * P lam = P lam * V := by
      intro lam hlam
      by_cases hne : star lam ≠ α
      · exact hcomm_ne lam hlam hne
      · push Not at hne
        have hlam_eq : lam = star α := by rw [← hne, star_star]
        subst hlam_eq
        have hsum := sum_unitaryEigenproj hW μ
        have hsplit : P (star α) + ∑ β ∈ S_eig.erase (star α), P β = 1 := by
          simpa [P, S_eig] using (Finset.add_sum_erase S_eig P hlam).trans hsum
        have hPα : P (star α) = 1 - ∑ β ∈ S_eig.erase (star α), P β :=
          eq_sub_of_add_eq hsplit
        have hcomm_sum : V * (∑ β ∈ S_eig.erase (star α), P β) =
            (∑ β ∈ S_eig.erase (star α), P β) * V := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun β hβ => ?_
          have hβ_mem : β ∈ S_eig := Finset.mem_of_mem_erase hβ
          have hβ_ne : star β ≠ α := by
            intro hEq
            have : β = star α := by rw [← hEq, star_star]
            exact (Finset.mem_erase.mp hβ).1 this
          exact hcomm_ne β hβ_mem hβ_ne
        rw [hPα, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hcomm_sum]
    have hU_sum := eq_sum_smul_unitaryEigenproj hW hdiag
    calc U * V = (∑ lam ∈ S_eig, lam • P lam) * V := by rw [← hU_sum]
      _ = ∑ lam ∈ S_eig, lam • (P lam * V) := by simp only [Matrix.sum_mul, Matrix.smul_mul]
      _ = ∑ lam ∈ S_eig, lam • (V * P lam) := by
          refine Finset.sum_congr rfl fun lam hlam => by rw [hcomm_all lam hlam]
      _ = V * (∑ lam ∈ S_eig, lam • P lam) := by simp only [Matrix.mul_sum, Matrix.mul_smul]
      _ = V * U := by rw [← hU_sum]

/-- A non-scalar unitary with at most `2` distinct eigenvalues yields an orthogonal
projection `P` with `span {1, U} = span {1, P}`. -/
private lemma two_eigs_gives_proj {d : ℕ}
    {U W : Matrix (Fin d) (Fin d) ℂ} {μ : Fin d → ℂ}
    (hW : IsUnitary W) (hdiag : Wᴴ * U * W = Matrix.diagonal μ)
    (hnot_sc : ∀ c : ℂ, U ≠ c • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hcard_le : (Finset.univ.image μ).card ≤ 2) :
    ∃ (P : Matrix (Fin d) (Fin d) ℂ) (lam1 lam2 : ℂ),
      lam1 ≠ lam2 ∧ Pᴴ = P ∧ P * P = P ∧
      U = lam2 • (1 : Matrix (Fin d) (Fin d) ℂ) + (lam1 - lam2) • P ∧
      P = (lam1 - lam2)⁻¹ • (U - lam2 • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  classical
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd : d = 0 := by omega
    subst hd
    exact hnot_sc 0 (Subsingleton.elim _ _)
  have hne_S : (Finset.univ.image μ).Nonempty :=
    ⟨μ ⟨0, hd_pos⟩, Finset.mem_image_of_mem μ (Finset.mem_univ _)⟩
  have hcard_pos : 1 ≤ (Finset.univ.image μ).card := Finset.one_le_card.mpr hne_S
  have hcard_ne_one : (Finset.univ.image μ).card ≠ 1 := by
    intro h1
    rcases Finset.card_eq_one.mp h1 with ⟨lam0, hS⟩
    have hμ_const : ∀ i : Fin d, μ i = lam0 := by
      intro i
      have hi : μ i ∈ ({lam0} : Finset ℂ) := hS ▸ Finset.mem_image_of_mem μ (Finset.mem_univ i)
      exact Finset.mem_singleton.mp hi
    have hU_sc : U = lam0 • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have hdiag' : Matrix.diagonal μ = lam0 • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [hμ_const i]
        · simp [hij]
      calc U = (W * Wᴴ) * U * (W * Wᴴ) := by rw [hW.1, Matrix.one_mul, Matrix.mul_one]
        _ = W * (Wᴴ * U * W) * Wᴴ := by simp [Matrix.mul_assoc]
        _ = W * (lam0 • 1) * Wᴴ := by rw [hdiag, hdiag']
        _ = lam0 • (W * Wᴴ) := by simp
        _ = lam0 • 1 := by rw [hW.1]
    exact hnot_sc lam0 hU_sc
  have hcard2 : (Finset.univ.image μ).card = 2 := by omega
  rcases Finset.card_eq_two.mp hcard2 with ⟨lam1, lam2, hne, hS⟩
  let P := unitaryEigenproj W μ lam1
  let Q := unitaryEigenproj W μ lam2
  have hsum : P + Q = 1 := by
    have h := sum_unitaryEigenproj hW μ
    rw [hS, Finset.sum_pair hne] at h
    exact h
  have hU_eq : U = lam1 • P + lam2 • Q := by
    have h := eq_sum_smul_unitaryEigenproj hW hdiag
    rw [hS, Finset.sum_pair hne] at h
    exact h
  have hU_form : U = lam2 • (1 : Matrix (Fin d) (Fin d) ℂ) + (lam1 - lam2) • P := by
    have hQ : Q = 1 - P := eq_sub_of_add_eq' hsum
    rw [hU_eq, hQ, smul_sub, sub_smul]
    abel
  have hP_form : P = (lam1 - lam2)⁻¹ • (U - lam2 • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    have hne' : lam1 - lam2 ≠ 0 := sub_ne_zero.mpr hne
    rw [hU_form, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hne', one_smul]
  exact ⟨P, lam1, lam2, hne, unitaryEigenproj_conjTranspose W μ lam1,
    unitaryEigenproj_mul_self hW μ lam1, hU_form, hP_form⟩

/-! ### Part 2: Commuting `r = 3, s = 4` case via torus locus + 5D Fenchel–Bunt -/

/-- Frobenius real inner product on `hermSubmodule 3`: `⟪A, B⟫ = (A * B).trace.re`. -/
private def hermInner (A B : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  (A * B).trace.re

private lemma hermInner_self_eq_sum_normSq {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : Aᴴ = A) :
    hermInner A A = ∑ i : Fin 3, ∑ j : Fin 3, Complex.normSq (A i j) := by
  simp only [hermInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : A j i = star (A i j) := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M j i) hA
    simpa [Matrix.conjTranspose_apply] using h.symm
  rw [hji, mul_star_self_eq_normSq, Complex.ofReal_re]

private lemma hermInner_self_eq_zero_iff {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : Aᴴ = A) :
    hermInner A A = 0 ↔ A = 0 := by
  rw [hermInner_self_eq_sum_normSq hA]
  constructor
  · intro h0
    ext i j
    have hi : ∑ j' : Fin 3, Complex.normSq (A i j') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
        Finset.sum_nonneg fun j' _ => Complex.normSq_nonneg _).mp h0 i (Finset.mem_univ i)
    have hij : Complex.normSq (A i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => Complex.normSq_nonneg _).mp hi j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  · intro h0; subst h0; simp

private lemma hermInner_add_left (A₁ A₂ B : Matrix (Fin 3) (Fin 3) ℂ) :
    hermInner (A₁ + A₂) B = hermInner A₁ B + hermInner A₂ B := by
  simp [hermInner, Matrix.add_mul, Matrix.trace_add]

private lemma hermInner_smul_left (t : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    hermInner (t • A) B = t * hermInner A B := by
  rw [hermInner, real_smul_matrix_eq_complex_smul, Matrix.smul_mul, Matrix.trace_smul]
  simp [hermInner]

private lemma hermInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (B : Matrix (Fin 3) (Fin 3) ℂ) :
    hermInner (∑ i ∈ s, f i) B = ∑ i ∈ s, hermInner (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermInner]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, hermInner_add_left, ih, Finset.sum_insert ha]

private lemma hermInner_add_right (A B₁ B₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    hermInner A (B₁ + B₂) = hermInner A B₁ + hermInner A B₂ := by
  simp [hermInner, Matrix.mul_add, Matrix.trace_add]

private lemma hermInner_smul_right (t : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    hermInner A (t • B) = t * hermInner A B := by
  rw [hermInner, real_smul_matrix_eq_complex_smul, Matrix.mul_smul, Matrix.trace_smul]
  simp [hermInner]

/-- Extract 3 independent diagonal coordinate indices and the dual coordinate basis `E`
for any 3-dimensional subspace `L` of diagonal `d × d` complex matrices. -/
private lemma exists_diag_basis_three {d : ℕ}
    (L : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hcrL : Module.finrank ℂ L = 3)
    (hdiagL : ∀ X ∈ L, ∀ i j : Fin d, i ≠ j → X i j = 0) :
    ∃ (idx : Fin 3 → Fin d) (E : Fin 3 → Matrix (Fin d) (Fin d) ℂ),
      (∀ k, E k ∈ L) ∧
      (∀ k j, E k (idx j) (idx j) = if j = k then 1 else 0) ∧
      (∀ X ∈ L, ∑ k : Fin 3, (X (idx k) (idx k)) • E k = X) ∧
      Submodule.span ℂ (Set.range E) = L := by
  classical
  let bL := Module.finBasisOfFinrankEq ℂ L hcrL
  let rowVec : Fin d → Fin 3 → ℂ := fun i k => (bL k).1 i i
  have hrow_span : Submodule.span ℂ (Set.range rowVec) = ⊤ := by
    by_contra hne_top
    let R := Submodule.span ℂ (Set.range rowVec)
    have hR_lt : Module.finrank ℂ R < 3 := by
      have hle : Module.finrank ℂ R ≤ 3 := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le R
      have hneq : Module.finrank ℂ R ≠ 3 := by
        intro heq
        apply hne_top
        exact Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using heq)
      omega
    let evRow : (Fin 3 → ℂ) →ₗ[ℂ] (R →ₗ[ℂ] ℂ) :=
      { toFun := fun c =>
          { toFun := fun r => ∑ k : Fin 3, c k * r.1 k
            map_add' := fun r₁ r₂ => by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun a r => by
              simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring }
        map_add' := fun c₁ c₂ => by ext r; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c => by
          ext r
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
            LinearMap.smul_apply, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring }
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker evRow) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker evRow
      have h2 : Module.finrank ℂ (LinearMap.range evRow) ≤ Module.finrank ℂ (R →ₗ[ℂ] ℂ) :=
        Submodule.finrank_le _
      have h3 : Module.finrank ℂ (R →ₗ[ℂ] ℂ) = Module.finrank ℂ R := by
        rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
      rw [Module.finrank_fin_fun] at h1
      omega
    have hker_ne : LinearMap.ker evRow ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne with ⟨c, hc_ker, hc_ne⟩
    have hsum_zero : ∑ k : Fin 3, c k • bL k = 0 := by
      apply Subtype.ext; ext i j
      simp only [Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Matrix.zero_apply]
      by_cases hij : i = j
      · subst hij
        have hri : rowVec i ∈ R := Submodule.subset_span ⟨i, rfl⟩
        have h0 := congrArg (fun f : R →ₗ[ℂ] ℂ => f ⟨rowVec i, hri⟩) (LinearMap.mem_ker.mp hc_ker)
        simpa [evRow, rowVec] using h0
      · refine Finset.sum_eq_zero fun k _ => ?_
        rw [hdiagL (bL k).1 (bL k).2 i j hij, mul_zero]
    have hc_all := Fintype.linearIndependent_iff.mp bL.linearIndependent c hsum_zero
    exact hc_ne (funext hc_all)
  have hex_idx : ∃ idx : Fin 3 → Fin d, LinearIndependent ℂ (fun j : Fin 3 => rowVec (idx j)) := by
    have hex0 : ∃ i₀ : Fin d, rowVec i₀ ≠ 0 := by
      by_contra h0; push Not at h0
      have hbot : Submodule.span ℂ (Set.range rowVec) = ⊥ := by
        rw [Submodule.span_eq_bot]; rintro _ ⟨i, rfl⟩; exact h0 i
      rw [hrow_span] at hbot
      have := congrArg (fun S : Submodule ℂ (Fin 3 → ℂ) => Module.finrank ℂ S) hbot
      simp at this
    rcases hex0 with ⟨i₀, hi₀⟩
    have hex1 : ∃ i₁ : Fin d, rowVec i₁ ∉ Submodule.span ℂ ({rowVec i₀} : Set _) := by
      by_contra h1; push Not at h1
      have hle : (⊤ : Submodule ℂ (Fin 3 → ℂ)) ≤ Submodule.span ℂ ({rowVec i₀} : Set _) := by
        rw [← hrow_span, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h1 i
      have hfin := Submodule.finrank_mono hle
      have h1fin : Module.finrank ℂ (Submodule.span ℂ ({rowVec i₀} : Set _)) ≤ 1 := by
        simpa using finrank_span_le_card (R := ℂ) ({rowVec i₀} : Set _)
      simp at hfin
      omega
    rcases hex1 with ⟨i₁, hi₁⟩
    have hex2 : ∃ i₂ : Fin d, rowVec i₂ ∉ Submodule.span ℂ ({rowVec i₀, rowVec i₁} : Set _) := by
      by_contra h2; push Not at h2
      have hle : (⊤ : Submodule ℂ (Fin 3 → ℂ)) ≤ Submodule.span ℂ ({rowVec i₀, rowVec i₁} : Set _) := by
        rw [← hrow_span, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h2 i
      have hfin := Submodule.finrank_mono hle
      have h2fin : Module.finrank ℂ (Submodule.span ℂ ({rowVec i₀, rowVec i₁} : Set _)) ≤ 2 := by
        have h := finrank_span_le_card (R := ℂ) ({rowVec i₀, rowVec i₁} : Set _)
        have hc : ({rowVec i₀, rowVec i₁} : Set _).toFinset.card ≤ 2 := by
          calc ({rowVec i₀, rowVec i₁} : Set _).toFinset.card
              = ({rowVec i₀, rowVec i₁} : Finset _).card := by congr 1; ext x; simp
            _ ≤ 2 := Finset.card_le_two
        exact h.trans hc
      simp at hfin
      omega
    rcases hex2 with ⟨i₂, hi₂⟩
    refine ⟨![i₀, i₁, i₂], ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • rowVec i₀ + g 1 • rowVec i₁ + g 2 • rowVec i₂ = 0 := by
      simpa [Fin.sum_univ_three] using hg
    have hg2 : g 2 = 0 := by
      by_contra h2
      apply hi₂
      have heq : rowVec i₂ = (-(g 0 / g 2)) • rowVec i₀ + (-(g 1 / g 2)) • rowVec i₁ := by
        ext k
        have h0 := congrFun hg' k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
        field_simp [h2]
        linear_combination h0
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    rw [hg2, zero_smul, add_zero] at hg'
    have hg1 : g 1 = 0 := by
      by_contra h1
      apply hi₁
      have heq : rowVec i₁ = (-(g 0 / g 1)) • rowVec i₀ := by
        ext k
        have h0 := congrFun hg' k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
        field_simp [h1]
        linear_combination h0
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    rw [hg1, zero_smul, add_zero] at hg'
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hg').resolve_right hi₀
    intro k; fin_cases k <;> assumption
  rcases hex_idx with ⟨idx, hidx_li⟩
  let ev : L →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun X j => X.1 (idx j) (idx j)
      map_add' := fun X Y => by ext j; rfl
      map_smul' := fun a X => by ext j; rfl }
  have hev_inj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro X hX
    rw [LinearMap.mem_ker] at hX
    let c : Fin 3 → ℂ := bL.repr X
    have hX_sum : ∑ k : Fin 3, c k • bL k = X := bL.sum_repr X
    have hdot0 : ∀ j : Fin 3, ∑ k : Fin 3, c k * rowVec (idx j) k = 0 := by
      intro j
      have h0 := congrFun hX j
      have hval := congrArg (fun Y : L => Y.1 (idx j) (idx j)) hX_sum
      simp only [Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul] at hval
      simpa [ev, rowVec, hval] using h0
    have hspan_top : Submodule.span ℂ (Set.range fun j : Fin 3 => rowVec (idx j)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hidx_li, Fintype.card_fin, Module.finrank_fin_fun])
    have hc0 : c = 0 := by
      ext k
      have hek : (Pi.single k (1 : ℂ) : Fin 3 → ℂ) ∈
          Submodule.span ℂ (Set.range fun j : Fin 3 => rowVec (idx j)) := by
        rw [hspan_top]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hek
      rcases hek with ⟨a, ha⟩
      calc c k = ∑ m : Fin 3, c m * (Pi.single k (1 : ℂ) : Fin 3 → ℂ) m := by
              rw [Finset.sum_eq_single k]
              · simp
              · intro m _ hmk; simp [Pi.single_eq_of_ne hmk]
              · intro hk; exact absurd (Finset.mem_univ k) hk
        _ = ∑ m : Fin 3, c m * (∑ j : Fin 3, a j * rowVec (idx j) m) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              have hm := congrFun ha m
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hm
              rw [← hm]
        _ = ∑ j : Fin 3, a j * (∑ m : Fin 3, c m * rowVec (idx j) m) := by
              trans ∑ m, ∑ j, a j * (c m * rowVec (idx j) m)
              · refine Finset.sum_congr rfl fun m _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
        _ = 0 := by simp [hdot0]
    rw [← hX_sum, hc0]
    simp
  have hev_bij : Function.Bijective ev := by
    refine ⟨hev_inj, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hfin := (LinearEquiv.ofInjective ev hev_inj).finrank_eq
    rw [Module.finrank_fin_fun]
    omega
  let eL : L ≃ₗ[ℂ] (Fin 3 → ℂ) := LinearEquiv.ofBijective ev hev_bij
  let E : Fin 3 → Matrix (Fin d) (Fin d) ℂ := fun k => (eL.symm (Pi.single k 1)).1
  have hE_mem : ∀ k : Fin 3, E k ∈ L := fun k => (eL.symm (Pi.single k 1)).2
  have hE_idx : ∀ k j : Fin 3, E k (idx j) (idx j) = if j = k then 1 else 0 := by
    intro k j
    have h := congrFun (eL.apply_symm_apply (Pi.single (M := fun _ => ℂ) k (1 : ℂ))) j
    change E k (idx j) (idx j) = (Pi.single (M := fun _ => ℂ) k (1 : ℂ)) j at h
    rw [h]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  have hE_repr : ∀ X ∈ L, ∑ k : Fin 3, (X (idx k) (idx k)) • E k = X := by
    intro X hX
    have h1 : eL (∑ k : Fin 3, (X (idx k) (idx k)) • eL.symm (Pi.single k 1)) = eL ⟨X, hX⟩ := by
      ext j
      simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp [eL, ev]
      · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h2 := congrArg Subtype.val (eL.injective h1)
    simpa [E] using h2
  have hE_span : Submodule.span ℂ (Set.range E) = L := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hE_mem k
    · intro X hX
      rw [← hE_repr X hX]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact ⟨idx, E, hE_mem, hE_idx, hE_repr, hE_span⟩

private def diagQ {d : ℕ} (E : Fin 3 → Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.vecMulVec (star fun k => E k i i) (fun k => E k i i)

private def diagPsi {d : ℕ} (E : Fin 3 → Matrix (Fin d) (Fin d) ℂ) :
    hermSubmodule 3 →ₗ[ℝ] (Fin d → ℝ) where
  toFun H i := hermInner (diagQ E i) H.1
  map_add' H₁ H₂ := by ext i; exact hermInner_add_right (diagQ E i) H₁.1 H₂.1
  map_smul' t H := by ext i; exact hermInner_smul_right t (diagQ E i) H.1

private def allOnesHerm3 : hermSubmodule 3 :=
  ⟨Matrix.vecMulVec (fun _ : Fin 3 => (1 : ℂ)) (star fun _ : Fin 3 => (1 : ℂ)), by
    show (Matrix.vecMulVec (fun _ : Fin 3 => (1 : ℂ)) (star fun _ : Fin 3 => (1 : ℂ)))ᴴ = _
    ext p r
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply]⟩

/-- From a diagonal basis `E` of `krausSubspace Φ` with `operatorSystemDim Φ = 4` and `1 ∈ L`,
extract the 5D kernel `ker (diagPsi E)`, the 4th independent row `i₃`, permutation `σ`, and
phase rotations `η` reducing the affine constraint `diagPsi E H = 1` to 4 rows. -/
private lemma exists_diag_fourth_row {d : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    {idx : Fin 3 → Fin d} {E : Fin 3 → Matrix (Fin d) (Fin d) ℂ}
    (hs : operatorSystemDim Φ = 4)
    (h1L : (1 : Matrix (Fin d) (Fin d) ℂ) ∈ krausSubspace Φ)
    (hdiagL : ∀ X ∈ krausSubspace Φ, ∀ i j : Fin d, i ≠ j → X i j = 0)
    (hE_mem : ∀ k : Fin 3, E k ∈ krausSubspace Φ)
    (hE_idx : ∀ k j : Fin 3, E k (idx j) (idx j) = if j = k then 1 else 0)
    (hE_repr : ∀ X ∈ krausSubspace Φ, ∑ k : Fin 3, (X (idx k) (idx k)) • E k = X)
    (hE_span : Submodule.span ℂ (Set.range E) = krausSubspace Φ) :
    (∀ (H : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin d), i ≠ j → (opSysMap E H) i j = 0) ∧
    (∀ (H : hermSubmodule 3) (i : Fin d), (opSysMap E H.1) i i = (hermInner (diagQ E i) H.1 : ℂ)) ∧
    Module.finrank ℝ (LinearMap.ker (diagPsi E)) = 5 ∧
    (∀ j : Fin 3, diagQ E (idx j) = Matrix.single j j (1 : ℂ)) ∧
    (∀ i : Fin d, hermInner (diagQ E i) allOnesHerm3.1 = 1) ∧
    ∃ (i₃ : Fin d) (σ : Equiv.Perm (Fin 3)) (η : Fin 3 → ℂ),
      (∀ H : hermSubmodule 3,
        (∀ j : Fin 3, hermInner (diagQ E (idx j)) H.1 = 1) →
        hermInner (diagQ E i₃) H.1 = 1 →
        ∀ i : Fin d, hermInner (diagQ E i) H.1 = 1) ∧
      E (σ 0) i₃ i₃ ≠ 0 ∧ E (σ 1) i₃ i₃ ≠ 0 ∧
      (∀ j : Fin 3, ‖η j‖ = 1) ∧
      (∀ j : Fin 3, η j * E (σ j) i₃ i₃ = (‖E (σ j) i₃ i₃‖ : ℂ)) ∧
      (∀ j : Fin 3, star (η j) * η j = 1) := by
  classical
  let v : Fin d → Fin 3 → ℂ := fun i k => E k i i
  let Q : Fin d → Matrix (Fin 3) (Fin 3) ℂ := diagQ E
  have hQ_herm : ∀ i : Fin d, Q i ∈ hermSubmodule 3 := by
    intro i
    show (Q i)ᴴ = Q i
    ext p r
    simp only [Q, diagQ, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      star_mul', star_star]
    ring
  have hopSys_diag : ∀ (H : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin d),
      i ≠ j → (opSysMap E H) i j = 0 := by
    intro H i j hij
    simp only [opSysMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => ?_
    have hmul0 : ∑ k : Fin d, star (E p k i) * E r k j = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k = i
      · subst hki; rw [hdiagL (E r) (hE_mem r) k j hij, mul_zero]
      · rw [hdiagL (E p) (hE_mem p) k i hki, star_zero, zero_mul]
    rw [hmul0, mul_zero]
  have hopSys_entry : ∀ (H : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin d),
      (opSysMap E H) i i = (Q i * H).trace := by
    intro H i
    simp only [opSysMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.trace, Matrix.diag,
      Q, diagQ, Matrix.vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    have hsum_k : ∑ k : Fin d, star (E p k i) * E r k i = star (v i p) * v i r := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki; rw [hdiagL (E p) (hE_mem p) k i hki, star_zero, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum_k]
    ring
  have hopSys_re_eq : ∀ (H : hermSubmodule 3) (i : Fin d),
      (opSysMap E H.1) i i = (hermInner (Q i) H.1 : ℂ) := by
    intro H i
    have hherm : (opSysMap E H.1)ᴴ = opSysMap E H.1 := by
      rw [opSysMap_conjTranspose, H.2]
    have hconj_eq : star ((opSysMap E H.1) i i) = (opSysMap E H.1) i i := by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i i) hherm
      simpa [Matrix.conjTranspose_apply] using h
    have him0 : ((opSysMap E H.1) i i).im = 0 := by
      have h := congrArg Complex.im hconj_eq
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    apply Complex.ext
    · rw [hopSys_entry]; rfl
    · simp [him0]
  let Ψ : hermSubmodule 3 →ₗ[ℝ] (Fin d → ℝ) := diagPsi E
  let T_R : hermSubmodule 3 →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    (opSysMap E).restrictScalars ℝ |>.comp (hermSubmodule 3).subtype
  have hker_eq : LinearMap.ker Ψ = LinearMap.ker T_R := by
    ext H
    simp only [LinearMap.mem_ker, Ψ, diagPsi, T_R, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_comp, LinearMap.coe_restrictScalars, Submodule.coe_subtype, Function.comp_apply]
    constructor
    · intro h0
      ext i j
      by_cases hij : i = j
      · subst hij
        have hi : hermInner (Q i) H.1 = 0 := congrFun h0 i
        rw [hopSys_re_eq H i, hi, Complex.ofReal_zero]; rfl
      · exact hopSys_diag H.1 i j hij
    · intro h0
      ext i
      have hi := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (M i i).re) h0
      rw [hopSys_re_eq H i, Complex.ofReal_re] at hi
      exact hi
  have hfin_ker : Module.finrank ℝ (LinearMap.ker Ψ) = 5 := by
    rw [hker_eq]
    have hrange_TR : LinearMap.range T_R = (hermSubmodule 3).map ((opSysMap E).restrictScalars ℝ) := by
      ext Z; simp [T_R, Submodule.mem_map]
    have hfin_range : Module.finrank ℝ (LinearMap.range T_R) = 4 := by
      rw [hrange_TR, finrank_real_herm_image_eq_complex_range (opSysMap E) (opSysMap_conjTranspose E),
        range_opSysMap_eq_operatorSystem hE_span]
      exact hs
    have h1 := LinearMap.finrank_range_add_finrank_ker T_R
    rw [hfin_range, finrank_hermSubmodule 3] at h1
    omega
  -- Real span W_Q of {Q i} in hermSubmodule 3 has finrank = 4
  let Qsub : Fin d → hermSubmodule 3 := fun i => ⟨Q i, hQ_herm i⟩
  let W_Q : Submodule ℝ (hermSubmodule 3) := Submodule.span ℝ (Set.range Qsub)
  have hWQ_disj : W_Q ⊓ LinearMap.ker Ψ = ⊥ := by
    rw [eq_bot_iff]
    intro H ⟨hH_W, hH_K⟩
    rw [Submodule.mem_bot]
    change H ∈ Submodule.span ℝ (Set.range Qsub) at hH_W
    rw [Submodule.mem_span_range_iff_exists_fun] at hH_W
    rcases hH_W with ⟨α, hα⟩
    have hval : H.1 = ∑ i : Fin d, α i • Q i := by
      have h := congrArg Subtype.val hα
      simpa [Qsub] using h.symm
    have hinner0 : hermInner H.1 H.1 = 0 := by
      have h0 : hermInner (∑ i : Fin d, α i • Q i) H.1 = 0 := by
        rw [hermInner_sum_left]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hermInner_smul_left]
        have hi : hermInner (Q i) H.1 = 0 := congrFun (LinearMap.mem_ker.mp hH_K) i
        rw [hi, mul_zero]
      rwa [← hval] at h0
    exact Subtype.ext ((hermInner_self_eq_zero_iff H.2).mp hinner0)
  have hfin_WQ : Module.finrank ℝ W_Q = 4 := by
    have hle9 : Module.finrank ℝ W_Q + Module.finrank ℝ (LinearMap.ker Ψ) ≤ 9 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W_Q (LinearMap.ker Ψ)
      rw [hWQ_disj, finrank_bot, add_zero] at h1
      have h2 := Submodule.finrank_le (W_Q ⊔ LinearMap.ker Ψ)
      rw [finrank_hermSubmodule 3] at h2
      omega
    have : Module.Free ℝ W_Q := Module.Free.of_divisionRing ℝ W_Q
    let bQ := Module.finBasis ℝ W_Q
    let projQ : hermSubmodule 3 →ₗ[ℝ] (Fin (Module.finrank ℝ W_Q) → ℝ) :=
      { toFun := fun H k => hermInner (bQ k).1.1 H.1
        map_add' := fun H₁ H₂ => by ext k; exact hermInner_add_right _ _ _
        map_smul' := fun t H => by ext k; exact hermInner_smul_right t _ _ }
    have hker_le : LinearMap.ker projQ ≤ LinearMap.ker Ψ := by
      intro H hH
      rw [LinearMap.mem_ker] at hH ⊢
      ext i
      have hi_mem : Qsub i ∈ W_Q := Submodule.subset_span ⟨i, rfl⟩
      have hrepr := bQ.sum_repr ⟨Qsub i, hi_mem⟩
      have hval : Q i = ∑ k, bQ.repr ⟨Qsub i, hi_mem⟩ k • (bQ k).1.1 := by
        have h := congrArg (fun u : W_Q => u.1.1) hrepr
        simpa only [Submodule.coe_sum, SetLike.val_smul, Qsub] using h.symm
      change hermInner (Q i) H.1 = 0
      rw [hval, hermInner_sum_left]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hermInner_smul_left]
      have hk := congrFun hH k
      simp only [projQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hk
      rw [hk, mul_zero]
    have hge9 : 9 ≤ Module.finrank ℝ W_Q + Module.finrank ℝ (LinearMap.ker Ψ) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker projQ
      rw [finrank_hermSubmodule 3] at h1
      have h2 : Module.finrank ℝ (LinearMap.range projQ) ≤ Module.finrank ℝ W_Q := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range projQ)
      have h3 : Module.finrank ℝ (LinearMap.ker projQ) ≤ Module.finrank ℝ (LinearMap.ker Ψ) :=
        Submodule.finrank_mono hker_le
      omega
    omega
  have hQ_idx : ∀ j : Fin 3, Q (idx j) = Matrix.single j j (1 : ℂ) := by
    intro j
    ext p r
    simp only [Q, diagQ, Matrix.vecMulVec_apply, Pi.star_apply, hE_idx]
    by_cases hp : j = p
    · subst hp
      by_cases hr' : j = r
      · subst hr'; simp
      · simp [Matrix.single, hr']
    · simp [Matrix.single, hp]
  have hli_diag : LinearIndependent ℝ (fun j : Fin 3 => Qsub (idx j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h0 := congrArg (fun H : hermSubmodule 3 => (H.1 j j).re) hg
    simp only [Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul, ZeroMemClass.coe_zero, Matrix.zero_apply, Complex.zero_re] at h0
    have hterm : ∀ k : Fin 3, ((g k : ℂ) * (Qsub (idx k)).1 j j) = if k = j then (g j : ℂ) else 0 := by
      intro k
      change (g k : ℂ) * Q (idx k) j j = _
      rw [hQ_idx k]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Matrix.single, hkj]
    simp_rw [hterm] at h0
    simpa using h0
  have hex_i3 : ∃ i₃ : Fin d,
      Qsub i₃ ∉ Submodule.span ℝ (Set.range fun j : Fin 3 => Qsub (idx j)) := by
    by_contra hno; push Not at hno
    have hle : W_Q ≤ Submodule.span ℝ (Set.range fun j : Fin 3 => Qsub (idx j)) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hno i
    have hfin := Submodule.finrank_mono hle
    rw [hfin_WQ, finrank_span_eq_card hli_diag, Fintype.card_fin] at hfin
    omega
  rcases hex_i3 with ⟨i₃, hi₃_not⟩
  let Q4 : Fin 4 → hermSubmodule 3 := ![Qsub (idx 0), Qsub (idx 1), Qsub (idx 2), Qsub i₃]
  have hli_Q4 : LinearIndependent ℝ Q4 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • Qsub (idx 0) + g 1 • Qsub (idx 1) + g 2 • Qsub (idx 2) + g 3 • Qsub i₃ = 0 := by
      simpa [Fin.sum_univ_four, Q4] using hg
    have hg3 : g 3 = 0 := by
      by_contra h3
      apply hi₃_not
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![-(g 0 / g 3), -(g 1 / g 3), -(g 2 / g 3)], ?_⟩
      apply Subtype.ext; ext p r
      have h0 := congrArg (fun H : hermSubmodule 3 => H.1 p r) hg'
      simp only [Fin.sum_univ_three, Submodule.coe_add, SetLike.val_smul, Matrix.add_apply,
        Matrix.smul_apply, Complex.real_smul, ZeroMemClass.coe_zero, Matrix.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Complex.ofReal_neg, Complex.ofReal_div] at h0 ⊢
      have h3C : (g 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h3
      field_simp [h3C]
      linear_combination -h0
    rw [hg3, zero_smul, add_zero] at hg'
    have h3 := Fintype.linearIndependent_iff.mp hli_diag ![g 0, g 1, g 2]
      (by simpa [Fin.sum_univ_three] using hg')
    intro k; fin_cases k
    · exact h3 0
    · exact h3 1
    · exact h3 2
    · exact hg3
  have hWQ_eq : Submodule.span ℝ (Set.range Q4) = W_Q := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact Submodule.subset_span ⟨idx 0, rfl⟩
      · exact Submodule.subset_span ⟨idx 1, rfl⟩
      · exact Submodule.subset_span ⟨idx 2, rfl⟩
      · exact Submodule.subset_span ⟨i₃, rfl⟩
    · rw [hfin_WQ, finrank_span_eq_card hli_Q4, Fintype.card_fin]
  have hH₁_op : opSysMap E allOnesHerm3.1 = 1 := by
    have hsum1 : ∑ k : Fin 3, (1 : ℂ) • E k = (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have h := hE_repr 1 h1L
      simpa using h
    change opSysMap E (Matrix.vecMulVec (fun _ : Fin 3 => (1 : ℂ)) (star fun _ : Fin 3 => (1 : ℂ))) = 1
    rw [opSysMap_vecMulVec, hsum1, Matrix.conjTranspose_one, Matrix.one_mul]
  have hΨ_H₁ : ∀ i : Fin d, hermInner (Q i) allOnesHerm3.1 = 1 := by
    intro i
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (M i i).re) hH₁_op
    rw [hopSys_re_eq allOnesHerm3 i, Complex.ofReal_re] at h
    simpa using h
  have hΨ_of_four : ∀ H : hermSubmodule 3,
      (∀ j : Fin 3, hermInner (Q (idx j)) H.1 = 1) →
      hermInner (Q i₃) H.1 = 1 →
      ∀ i : Fin d, hermInner (Q i) H.1 = 1 := by
    intro H h3 h4 i
    have h4all : ∀ k : Fin 4, hermInner (Q4 k).1 H.1 = 1 := by
      intro k; fin_cases k
      · exact h3 0
      · exact h3 1
      · exact h3 2
      · exact h4
    have hi_mem : Qsub i ∈ Submodule.span ℝ (Set.range Q4) := by
      rw [hWQ_eq]; exact Submodule.subset_span ⟨i, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hi_mem
    rcases hi_mem with ⟨t, ht⟩
    have hval : Q i = ∑ k : Fin 4, t k • (Q4 k).1 := by
      have h := congrArg Subtype.val ht
      simpa [Qsub] using h.symm
    have ht_sum : ∑ k : Fin 4, t k = 1 := by
      have h1 := hΨ_H₁ i
      rw [hval, hermInner_sum_left] at h1
      have h2 : ∑ k : Fin 4, hermInner (t k • (Q4 k).1) allOnesHerm3.1 = ∑ k : Fin 4, t k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hermInner_smul_left]
        have hk : hermInner (Q4 k).1 allOnesHerm3.1 = 1 := by
          fin_cases k
          · exact hΨ_H₁ (idx 0)
          · exact hΨ_H₁ (idx 1)
          · exact hΨ_H₁ (idx 2)
          · exact hΨ_H₁ i₃
        rw [hk, mul_one]
      linarith
    rw [hval, hermInner_sum_left]
    calc ∑ k : Fin 4, hermInner (t k • (Q4 k).1) H.1
        = ∑ k : Fin 4, t k * hermInner (Q4 k).1 H.1 :=
          Finset.sum_congr rfl fun k _ => hermInner_smul_left _ _ _
      _ = ∑ k : Fin 4, t k := Finset.sum_congr rfl fun k _ => by rw [h4all k, mul_one]
      _ = 1 := ht_sum
  have htwo_nz : (v i₃ 0 ≠ 0 ∧ v i₃ 1 ≠ 0) ∨ (v i₃ 0 ≠ 0 ∧ v i₃ 2 ≠ 0) ∨
      (v i₃ 1 ≠ 0 ∧ v i₃ 2 ≠ 0) := by
    by_contra hno
    push Not at hno
    have hdiag_Q : ∀ p r : Fin 3, p ≠ r → Q i₃ p r = 0 := by
      intro p r hpr
      simp only [Q, diagQ, Matrix.vecMulVec_apply, Pi.star_apply]
      fin_cases p <;> fin_cases r <;> simp at hpr ⊢
      · by_cases h0 : v i₃ 0 = 0
        · simp [v] at h0; simp [h0]
        · have h1 := hno.1 h0; simp [v] at h1; simp [h1]
      · by_cases h0 : v i₃ 0 = 0
        · simp [v] at h0; simp [h0]
        · have h2 := hno.2.1 h0; simp [v] at h2; simp [h2]
      · by_cases h0 : v i₃ 0 = 0
        · simp [v] at h0; simp [h0]
        · have h1 := hno.1 h0; simp [v] at h1; simp [h1]
      · by_cases h1 : v i₃ 1 = 0
        · simp [v] at h1; simp [h1]
        · have h2 := hno.2.2 h1; simp [v] at h2; simp [h2]
      · by_cases h0 : v i₃ 0 = 0
        · simp [v] at h0; simp [h0]
        · have h2 := hno.2.1 h0; simp [v] at h2; simp [h2]
      · by_cases h1 : v i₃ 1 = 0
        · simp [v] at h1; simp [h1]
        · have h2 := hno.2.2 h1; simp [v] at h2; simp [h2]
    apply hi₃_not
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun j => Complex.normSq (v i₃ j), ?_⟩
    apply Subtype.ext; ext p r
    simp only [Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul]
    by_cases hpr : p = r
    · subst hpr
      rw [Finset.sum_eq_single p]
      · change ((Complex.normSq (v i₃ p) : ℝ) : ℂ) * Q (idx p) p p = Q i₃ p p
        rw [hQ_idx p]
        simp [Q, diagQ, v, Matrix.vecMulVec_apply, Complex.conj_mul', Complex.normSq_eq_norm_sq]
      · intro k _ hkp
        change ((Complex.normSq (v i₃ k) : ℝ) : ℂ) * Q (idx k) p p = 0
        rw [hQ_idx k]; simp [Matrix.single, hkp]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    · change ∑ k : Fin 3, ((Complex.normSq (v i₃ k) : ℝ) : ℂ) * Q (idx k) p r = Q i₃ p r
      rw [hdiag_Q p r hpr]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hQ_idx k]
      by_cases hkp : k = p
      · subst hkp; simp [Matrix.single, hpr]
      · simp [Matrix.single, hkp]
  have hex_perm : ∃ σ : Equiv.Perm (Fin 3), v i₃ (σ 0) ≠ 0 ∧ v i₃ (σ 1) ≠ 0 := by
    rcases htwo_nz with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Equiv.refl _, h0, h1⟩
    · exact ⟨Equiv.swap 1 2, by simpa [Equiv.swap_apply_def] using h0,
        by simpa [Equiv.swap_apply_def] using h2⟩
    · exact ⟨Equiv.swap 0 2, by simpa [Equiv.swap_apply_def] using h2,
        by simpa [Equiv.swap_apply_def] using h1⟩
  rcases hex_perm with ⟨σ, hσ0, hσ1⟩
  let η : Fin 3 → ℂ := fun j =>
    if h : v i₃ (σ j) = 0 then 1 else star (v i₃ (σ j)) / (‖v i₃ (σ j)‖ : ℂ)
  have hη_norm : ∀ j : Fin 3, ‖η j‖ = 1 := by
    intro j; dsimp [η]; split_ifs with h
    · simp
    · have hpos : (0 : ℝ) < ‖v i₃ (σ j)‖ := norm_pos_iff.mpr h
      simp [Complex.norm_real, div_self (ne_of_gt hpos)]
  have hη_mul : ∀ j : Fin 3, η j * v i₃ (σ j) = (‖v i₃ (σ j)‖ : ℂ) := by
    intro j; dsimp [η]; split_ifs with h
    · simp [h]
    · have hpos : (0 : ℝ) < ‖v i₃ (σ j)‖ := norm_pos_iff.mpr h
      have hne : (‖v i₃ (σ j)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hne]
  have hη_star_mul : ∀ j : Fin 3, star (η j) * η j = 1 := by
    intro j; rw [star_mul_self_eq_normSq, Complex.normSq_eq_norm_sq, hη_norm j]; norm_num
  exact ⟨hopSys_diag, hopSys_re_eq, hfin_ker, hQ_idx, hΨ_H₁,
    i₃, σ, η, hΨ_of_four, hσ0, hσ1, hη_norm, hη_mul, hη_star_mul⟩

private lemma exists_ker_proj_cont {d : ℕ} (E : Fin 3 → Matrix (Fin d) (Fin d) ℂ)
    (hfin_ker : Module.finrank ℝ (LinearMap.ker (diagPsi E)) = 5) :
    ∃ π : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] (Fin 5 → ℝ),
      Continuous π ∧
      ∀ (H : hermSubmodule 3), H ∈ LinearMap.ker (diagPsi E) → π H.1 = 0 → H.1 = 0 := by
  have : Module.Free ℝ (LinearMap.ker (diagPsi E)) :=
    Module.Free.of_divisionRing ℝ (LinearMap.ker (diagPsi E))
  let bK := Module.finBasisOfFinrankEq ℝ (LinearMap.ker (diagPsi E)) hfin_ker
  let ι : LinearMap.ker (diagPsi E) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
    (hermSubmodule 3).subtype.comp (LinearMap.ker (diagPsi E)).subtype
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  let eι : LinearMap.ker (diagPsi E) ≃ₗ[ℝ] LinearMap.range ι := LinearEquiv.ofInjective ι hι_inj
  rcases Submodule.exists_isCompl (LinearMap.range ι) with ⟨C, hC⟩
  let π : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] (Fin 5 → ℝ) :=
    LinearMap.ofIsCompl hC (bK.equivFun.toLinearMap.comp eι.symm.toLinearMap) 0
  refine ⟨π, LinearMap.continuous_of_finiteDimensional π, fun H hH hπ0 => ?_⟩
  have hval : π H.1 = bK.equivFun ⟨H, hH⟩ := by
    change LinearMap.ofIsCompl hC (bK.equivFun.toLinearMap.comp eι.symm.toLinearMap) 0
      (eι ⟨H, hH⟩ : Matrix (Fin 3) (Fin 3) ℂ) = bK.equivFun ⟨H, hH⟩
    rw [LinearMap.ofIsCompl_apply_left hC (eι ⟨H, hH⟩)]
    simp [eι]
  rw [hval] at hπ0
  have h0 : (⟨H, hH⟩ : LinearMap.ker (diagPsi E)) = 0 := by
    apply bK.equivFun.injective
    simpa using hπ0
  exact congrArg (fun u : LinearMap.ker (diagPsi E) => u.1.1) h0

private def torusSlot (p : ℂ × ℂ) : Fin 3 → ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => p.1
  | ⟨2, _⟩ => p.2

private def torusCoord (σ : Equiv.Perm (Fin 3)) (η : Fin 3 → ℂ) (p : ℂ × ℂ) (k : Fin 3) : ℂ :=
  torusSlot p (σ.symm k) * η (σ.symm k)

private def torusAtom (σ : Equiv.Perm (Fin 3)) (η : Fin 3 → ℂ) (p : ℂ × ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.vecMulVec (torusCoord σ η p) (star (torusCoord σ η p))

private lemma torusAtom_mem_herm (σ : Equiv.Perm (Fin 3)) (η : Fin 3 → ℂ) (p : ℂ × ℂ) :
    torusAtom σ η p ∈ hermSubmodule 3 := by
  show (torusAtom σ η p)ᴴ = torusAtom σ η p
  ext j k
  simp only [torusAtom, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    star_mul', star_star]
  ring

private lemma continuous_torusAtom (σ : Equiv.Perm (Fin 3)) (η : Fin 3 → ℂ) :
    Continuous (torusAtom σ η) := by
  have hslot : ∀ j : Fin 3, Continuous (fun p : ℂ × ℂ => torusSlot p j) := by
    intro j; fin_cases j
    · exact continuous_const
    · exact continuous_fst
    · exact continuous_snd
  have hcoord : ∀ k : Fin 3, Continuous (fun p : ℂ × ℂ => torusCoord σ η p k) := fun k =>
    (hslot (σ.symm k)).mul continuous_const
  apply continuous_pi; intro r
  apply continuous_pi; intro s
  exact (hcoord r).mul (continuous_star.comp (hcoord s))

private lemma torusCoord_isUnitary {d : ℕ}
    {idx : Fin 3 → Fin d} {E : Fin 3 → Matrix (Fin d) (Fin d) ℂ}
    {i₃ : Fin d} {σ : Equiv.Perm (Fin 3)} {η : Fin 3 → ℂ}
    (hopSys_diag : ∀ (H : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin d), i ≠ j → (opSysMap E H) i j = 0)
    (hopSys_re_eq : ∀ (H : hermSubmodule 3) (i : Fin d),
      (opSysMap E H.1) i i = (hermInner (diagQ E i) H.1 : ℂ))
    (hQ_idx : ∀ j : Fin 3, diagQ E (idx j) = Matrix.single j j (1 : ℂ))
    (hΨ_of_four : ∀ H : hermSubmodule 3,
      (∀ j : Fin 3, hermInner (diagQ E (idx j)) H.1 = 1) →
      hermInner (diagQ E i₃) H.1 = 1 →
      ∀ i : Fin d, hermInner (diagQ E i) H.1 = 1)
    (hη_norm : ∀ j : Fin 3, ‖η j‖ = 1)
    (hη_mul : ∀ j : Fin 3, η j * E (σ j) i₃ i₃ = (‖E (σ j) i₃ i₃‖ : ℂ))
    {p : ℂ × ℂ}
    (hp1 : ‖p.1‖ = 1) (hp2 : ‖p.2‖ = 1)
    (hp3 : ‖(‖E (σ 0) i₃ i₃‖ : ℂ) + (‖E (σ 1) i₃ i₃‖ : ℂ) * p.1 + (‖E (σ 2) i₃ i₃‖ : ℂ) * p.2‖ = 1) :
    IsUnitary (∑ k : Fin 3, torusCoord σ η p k • E k) := by
  apply isUnitary_of_conjTranspose_mul_eq_one
  rw [← opSysMap_vecMulVec]
  let Hp : hermSubmodule 3 := ⟨torusAtom σ η p, torusAtom_mem_herm σ η p⟩
  have hnorm_coord : ∀ k : Fin 3, ‖torusCoord σ η p k‖ = 1 := by
    intro k
    dsimp [torusCoord]
    rw [norm_mul, hη_norm, mul_one]
    generalize σ.symm k = j
    fin_cases j
    · simp [torusSlot]
    · exact hp1
    · exact hp2
  have hdiag_val : ∀ j : Fin 3, hermInner (diagQ E (idx j)) Hp.1 = 1 := by
    intro j
    rw [hQ_idx j]
    have htr : (Matrix.single j j (1 : ℂ) * torusAtom σ η p).trace = torusAtom σ η p j j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Matrix.single, Ne.symm hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro r _ hrj
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [Matrix.single, Ne.symm hrj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    change ((Matrix.single j j (1 : ℂ) * torusAtom σ η p).trace).re = 1
    rw [htr]
    simp only [torusAtom, Matrix.vecMulVec_apply, Pi.star_apply, mul_star_self_eq_normSq,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq, hnorm_coord j, one_pow]
  have h4th : hermInner (diagQ E i₃) Hp.1 = 1 := by
    change ((diagQ E i₃ * torusAtom σ η p).trace).re = 1
    have htr : (diagQ E i₃ * torusAtom σ η p).trace =
        star (∑ k : Fin 3, torusCoord σ η p k * E k i₃ i₃) *
          (∑ k : Fin 3, torusCoord σ η p k * E k i₃ i₃) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, diagQ, torusAtom,
        Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul', Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [htr, star_mul_self_eq_normSq, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hsum_eq : ∑ k : Fin 3, torusCoord σ η p k * E k i₃ i₃ =
        (‖E (σ 0) i₃ i₃‖ : ℂ) + (‖E (σ 1) i₃ i₃‖ : ℂ) * p.1 + (‖E (σ 2) i₃ i₃‖ : ℂ) * p.2 := by
      rw [← Equiv.sum_comp σ]
      simp only [Fin.sum_univ_three, torusCoord, Equiv.symm_apply_apply, torusSlot]
      have h0 := hη_mul 0; have h1 := hη_mul 1; have h2 := hη_mul 2
      calc (1 * η 0) * E (σ 0) i₃ i₃ + (p.1 * η 1) * E (σ 1) i₃ i₃ + (p.2 * η 2) * E (σ 2) i₃ i₃
          = (η 0 * E (σ 0) i₃ i₃) + p.1 * (η 1 * E (σ 1) i₃ i₃) + p.2 * (η 2 * E (σ 2) i₃ i₃) := by ring
        _ = (‖E (σ 0) i₃ i₃‖ : ℂ) + (‖E (σ 1) i₃ i₃‖ : ℂ) * p.1 + (‖E (σ 2) i₃ i₃‖ : ℂ) * p.2 := by
            rw [h0, h1, h2]; ring
    rw [hsum_eq, hp3]; norm_num
  have hall := hΨ_of_four Hp hdiag_val h4th
  ext i j
  by_cases hij : i = j
  · subst hij
    change (opSysMap E Hp.1) i i = (1 : Matrix (Fin d) (Fin d) ℂ) i i
    rw [hopSys_re_eq Hp i, hall i]; simp
  · change (opSysMap E Hp.1) i j = (1 : Matrix (Fin d) (Fin d) ℂ) i j
    rw [hopSys_diag Hp.1 i j hij]; simp [hij]

private lemma exists_torus_point_of_diag_unitary {d : ℕ}
    {idx : Fin 3 → Fin d} {E : Fin 3 → Matrix (Fin d) (Fin d) ℂ}
    {i₃ : Fin d} {σ : Equiv.Perm (Fin 3)} {η : Fin 3 → ℂ}
    {U : Matrix (Fin d) (Fin d) ℂ}
    (hU_unit : IsUnitary U)
    (hU_diag : ∀ i j : Fin d, i ≠ j → U i j = 0)
    (hU_repr : ∑ r : Fin 3, (U (idx r) (idx r)) • E r = U)
    (hη_norm : ∀ j : Fin 3, ‖η j‖ = 1)
    (hη_mul : ∀ j : Fin 3, η j * E (σ j) i₃ i₃ = (‖E (σ j) i₃ i₃‖ : ℂ))
    (hη_star_mul : ∀ j : Fin 3, star (η j) * η j = 1) :
    ∃ p : ℂ × ℂ,
      (‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧
        ‖(‖E (σ 0) i₃ i₃‖ : ℂ) + (‖E (σ 1) i₃ i₃‖ : ℂ) * p.1 + (‖E (σ 2) i₃ i₃‖ : ℂ) * p.2‖ = 1) ∧
      torusAtom σ η p =
        Matrix.vecMulVec (fun r => U (idx r) (idx r)) (star (fun r => U (idx r) (idx r))) := by
  let u : Fin 3 → ℂ := fun r => U (idx r) (idx r)
  have hU_diag_norm : ∀ i : Fin d, ‖U i i‖ = 1 := by
    intro i
    have h1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i i) hU_unit.2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    rw [Finset.sum_eq_single i] at h1
    · rw [star_mul_self_eq_normSq] at h1
      have hns : Complex.normSq (U i i) = 1 := by exact_mod_cast h1
      rw [Complex.normSq_eq_norm_sq] at hns
      nlinarith [norm_nonneg (U i i)]
    · intro r _ hri; rw [hU_diag r i hri, star_zero, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hu_norm : ∀ r : Fin 3, ‖u r‖ = 1 := fun r => hU_diag_norm (idx r)
  let ω : ℂ := u (σ 0) * star (η 0)
  have hω_norm : ‖ω‖ = 1 := by simp [ω, hu_norm, hη_norm]
  have hω_mul : ω * star ω = 1 := by
    rw [mul_star_self_eq_normSq, Complex.normSq_eq_norm_sq, hω_norm]; norm_num
  let z : ℂ := star ω * u (σ 1) * star (η 1)
  let w_pt : ℂ := star ω * u (σ 2) * star (η 2)
  have hz_norm : ‖z‖ = 1 := by simp [z, hω_norm, hu_norm, hη_norm]
  have hw_norm : ‖w_pt‖ = 1 := by simp [w_pt, hω_norm, hu_norm, hη_norm]
  have hcoord_eq : ∀ r : Fin 3, ω * torusCoord σ η (z, w_pt) r = u r := by
    intro r
    have hr_eq : r = σ (σ.symm r) := (σ.apply_symm_apply r).symm
    conv_rhs => rw [hr_eq]
    dsimp [torusCoord]
    generalize σ.symm r = j
    fin_cases j
    · simp only [torusSlot, one_mul, ω]
      calc (u (σ 0) * star (η 0)) * η 0 = u (σ 0) * (star (η 0) * η 0) := mul_assoc _ _ _
        _ = u (σ 0) := by rw [hη_star_mul 0, mul_one]
    · simp only [torusSlot, z]
      calc ω * (star ω * u (σ 1) * star (η 1) * η 1)
          = (ω * star ω) * u (σ 1) * (star (η 1) * η 1) := by ring
        _ = u (σ 1) := by rw [hω_mul, hη_star_mul 1, one_mul, mul_one]
    · simp only [torusSlot, w_pt]
      calc ω * (star ω * u (σ 2) * star (η 2) * η 2)
          = (ω * star ω) * u (σ 2) * (star (η 2) * η 2) := by ring
        _ = u (σ 2) := by rw [hω_mul, hη_star_mul 2, one_mul, mul_one]
  have hsum_norm :
      ‖(‖E (σ 0) i₃ i₃‖ : ℂ) + (‖E (σ 1) i₃ i₃‖ : ℂ) * z + (‖E (σ 2) i₃ i₃‖ : ℂ) * w_pt‖ = 1 := by
    have h1 : ω * ((‖E (σ 0) i₃ i₃‖ : ℂ) + (‖E (σ 1) i₃ i₃‖ : ℂ) * z + (‖E (σ 2) i₃ i₃‖ : ℂ) * w_pt) =
        U i₃ i₃ := by
      have hsum_eq : ∑ r : Fin 3, torusCoord σ η (z, w_pt) r * E r i₃ i₃ =
          (‖E (σ 0) i₃ i₃‖ : ℂ) + (‖E (σ 1) i₃ i₃‖ : ℂ) * z + (‖E (σ 2) i₃ i₃‖ : ℂ) * w_pt := by
        rw [← Equiv.sum_comp σ]
        simp only [Fin.sum_univ_three, torusCoord, Equiv.symm_apply_apply, torusSlot]
        have h0 := hη_mul 0; have h1 := hη_mul 1; have h2 := hη_mul 2
        calc (1 * η 0) * E (σ 0) i₃ i₃ + (z * η 1) * E (σ 1) i₃ i₃ + (w_pt * η 2) * E (σ 2) i₃ i₃
            = (η 0 * E (σ 0) i₃ i₃) + z * (η 1 * E (σ 1) i₃ i₃) + w_pt * (η 2 * E (σ 2) i₃ i₃) := by ring
          _ = (‖E (σ 0) i₃ i₃‖ : ℂ) + (‖E (σ 1) i₃ i₃‖ : ℂ) * z + (‖E (σ 2) i₃ i₃‖ : ℂ) * w_pt := by
              rw [h0, h1, h2]; ring
      rw [← hsum_eq, Finset.mul_sum]
      have hU_i3 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i₃ i₃) hU_repr
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hU_i3
      rw [← hU_i3]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, hcoord_eq r]
    have hn := congrArg norm h1
    rw [norm_mul, hω_norm, one_mul, hU_diag_norm i₃] at hn
    exact hn
  refine ⟨(z, w_pt), ⟨hz_norm, hw_norm, hsum_norm⟩, ?_⟩
  ext p r
  simp only [torusAtom, Matrix.vecMulVec_apply, Pi.star_apply]
  change torusCoord σ η (z, w_pt) p * star (torusCoord σ η (z, w_pt) r) = u p * star (u r)
  rw [← hcoord_eq p, ← hcoord_eq r]
  simp only [star_mul']
  calc torusCoord σ η (z, w_pt) p * star (torusCoord σ η (z, w_pt) r)
      = (ω * star ω) * (torusCoord σ η (z, w_pt) p * star (torusCoord σ η (z, w_pt) r)) := by
          rw [hω_mul, one_mul]
    _ = ω * torusCoord σ η (z, w_pt) p * (star (torusCoord σ η (z, w_pt) r) * star ω) := by ring
    _ = ω * torusCoord σ η (z, w_pt) p * (star ω * star (torusCoord σ η (z, w_pt) r)) := by ring

private lemma hermInner_sum_right {ι : Type*} (s : Finset ι) (A : Matrix (Fin 3) (Fin 3) ℂ)
    (f : ι → Matrix (Fin 3) (Fin 3) ℂ) :
    hermInner A (∑ i ∈ s, f i) = ∑ i ∈ s, hermInner A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermInner]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, hermInner_add_right, ih, Finset.sum_insert ha]

private lemma hermInner_sub_right (A B₁ B₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    hermInner A (B₁ - B₂) = hermInner A B₁ - hermInner A B₂ := by
  simp [hermInner, Matrix.mul_sub, Matrix.trace_sub]

private lemma fenchel_bunt_reduce_torus_atoms {d M₀ : ℕ}
    {E : Fin 3 → Matrix (Fin d) (Fin d) ℂ}
    {σ : Equiv.Perm (Fin 3)} {η : Fin 3 → ℂ}
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hfin_ker : Module.finrank ℝ (LinearMap.ker (diagPsi E)) = 5)
    (hatom_one : ∀ q : ℂ × ℂ,
      (‖q.1‖ = 1 ∧ ‖q.2‖ = 1 ∧ ‖(a : ℂ) + (b : ℂ) * q.1 + (c : ℂ) * q.2‖ = 1) →
      ∀ i : Fin d, hermInner (diagQ E i) (torusAtom σ η q) = 1)
    {w : Fin M₀ → ℝ} (hw_pos : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin M₀, w k = 1)
    {p : Fin M₀ → ℂ × ℂ}
    (hp_mem : ∀ k, ‖(p k).1‖ = 1 ∧ ‖(p k).2‖ = 1 ∧
      ‖(a : ℂ) + (b : ℂ) * (p k).1 + (c : ℂ) * (p k).2‖ = 1) :
    ∃ (K : ℕ) (w' : Fin K → ℝ) (p' : Fin K → ℂ × ℂ),
      K ≤ 5 ∧
      (∀ i, 0 < w' i) ∧
      (∑ i : Fin K, w' i = 1) ∧
      (∀ i, ‖(p' i).1‖ = 1 ∧ ‖(p' i).2‖ = 1 ∧
        ‖(a : ℂ) + (b : ℂ) * (p' i).1 + (c : ℂ) * (p' i).2‖ = 1) ∧
      ∑ i : Fin K, w' i • torusAtom σ η (p' i) = ∑ k : Fin M₀, w k • torusAtom σ η (p k) := by
  classical
  let L_abc : Set (ℂ × ℂ) :=
    { q : ℂ × ℂ | ‖q.1‖ = 1 ∧ ‖q.2‖ = 1 ∧ ‖(a : ℂ) + (b : ℂ) * q.1 + (c : ℂ) * q.2‖ = 1 }
  rcases exists_ker_proj_cont E hfin_ker with ⟨π, hπ_cont, hπ_inj⟩
  let φ_map : ℂ × ℂ → Fin 5 → ℝ := fun q => π (torusAtom σ η q - allOnesHerm3.1)
  have hφ_cont : Continuous φ_map := hπ_cont.comp ((continuous_torusAtom σ η).sub continuous_const)
  rcases torus_modulus_locus_covered_by_five a b c ha hb hc with
    ⟨m, S, hm, hS_sub, hS_conn, hL_cov⟩
  let A : Set (Fin 5 → ℝ) := φ_map '' L_abc
  let T : Fin m → Set (Fin 5 → ℝ) := fun j => φ_map '' S j
  have hT_sub : ∀ j, T j ⊆ A := fun j => Set.image_mono (hS_sub j)
  have hT_conn : ∀ j, IsPathConnected (T j) := fun j => (hS_conn j).image hφ_cont
  have hA_cov : A ⊆ ⋃ j, T j := by
    rintro _ ⟨q, hq, rfl⟩
    rcases Set.mem_iUnion.mp (hL_cov hq) with ⟨j, hj⟩
    exact Set.mem_iUnion.mpr ⟨j, q, hj, rfl⟩
  let y : Fin M₀ → Fin 5 → ℝ := fun k => φ_map (p k)
  have hy_mem : ∀ k : Fin M₀, y k ∈ A := fun k => ⟨p k, hp_mem k, rfl⟩
  rcases fenchel_bunt_path_connected 5 (by norm_num) A m hm T hT_sub hT_conn hA_cov
      M₀ w y hw_pos hw_sum hy_mem with
    ⟨K, w', y', hK_le, hw'_pos, hw'_sum, hy'_mem, hy'_eq⟩
  choose p' hp'_mem hp'_eq using fun i : Fin K => hy'_mem i
  let S_lhs : Matrix (Fin 3) (Fin 3) ℂ := ∑ i : Fin K, w' i • torusAtom σ η (p' i)
  let S_rhs : Matrix (Fin 3) (Fin 3) ℂ := ∑ k : Fin M₀, w k • torusAtom σ η (p k)
  have hdiff_herm : S_lhs - S_rhs ∈ hermSubmodule 3 := by
    refine Submodule.sub_mem (hermSubmodule 3) ?_ ?_
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (w' i) (torusAtom_mem_herm σ η (p' i))
    · exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (w k) (torusAtom_mem_herm σ η (p k))
  have hdiff_ker : (⟨S_lhs - S_rhs, hdiff_herm⟩ : hermSubmodule 3) ∈ LinearMap.ker (diagPsi E) := by
    rw [LinearMap.mem_ker]
    ext j
    change hermInner (diagQ E j) (S_lhs - S_rhs) = 0
    rw [hermInner_sub_right]
    have hL : hermInner (diagQ E j) S_lhs = 1 := by
      dsimp only [S_lhs]
      rw [hermInner_sum_right]
      calc ∑ i : Fin K, hermInner (diagQ E j) (w' i • torusAtom σ η (p' i))
          = ∑ i : Fin K, w' i * hermInner (diagQ E j) (torusAtom σ η (p' i)) :=
            Finset.sum_congr rfl fun i _ => hermInner_smul_right _ _ _
        _ = ∑ i : Fin K, w' i := Finset.sum_congr rfl fun i _ => by
            rw [hatom_one (p' i) (hp'_mem i) j, mul_one]
        _ = 1 := hw'_sum
    have hR : hermInner (diagQ E j) S_rhs = 1 := by
      dsimp only [S_rhs]
      rw [hermInner_sum_right]
      calc ∑ k : Fin M₀, hermInner (diagQ E j) (w k • torusAtom σ η (p k))
          = ∑ k : Fin M₀, w k * hermInner (diagQ E j) (torusAtom σ η (p k)) :=
            Finset.sum_congr rfl fun k _ => hermInner_smul_right _ _ _
        _ = ∑ k : Fin M₀, w k := Finset.sum_congr rfl fun k _ => by
            rw [hatom_one (p k) (hp_mem k) j, mul_one]
        _ = 1 := hw_sum
    rw [hL, hR, sub_self]
  have hπ_diff : π (S_lhs - S_rhs) = 0 := by
    have hrewrite : S_lhs - S_rhs =
        (∑ i : Fin K, w' i • (torusAtom σ η (p' i) - allOnesHerm3.1)) -
        (∑ k : Fin M₀, w k • (torusAtom σ η (p k) - allOnesHerm3.1)) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw'_sum, hw_sum, one_smul]
      dsimp only [S_lhs, S_rhs]
      abel
    rw [hrewrite, map_sub]
    have hlhs : π (∑ i : Fin K, w' i • (torusAtom σ η (p' i) - allOnesHerm3.1)) =
        ∑ i : Fin K, w' i • y' i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      exact congrArg (w' i • ·) (hp'_eq i)
    have hrhs : π (∑ k : Fin M₀, w k • (torusAtom σ η (p k) - allOnesHerm3.1)) =
        ∑ k : Fin M₀, w k • y k := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
    rw [hlhs, hrhs, hy'_eq, sub_self]
  have hS_eq : S_lhs = S_rhs := sub_eq_zero.mp (hπ_inj ⟨S_lhs - S_rhs, hdiff_herm⟩ hdiff_ker hπ_diff)
  exact ⟨K, w', p', hK_le, hw'_pos, hw'_sum, hp'_mem, hS_eq⟩

/-- Every mixed-unitary channel whose Kraus subspace consists of diagonal matrices and contains
the identity, with Choi rank `3` and operator-system dimension `4`, admits a mixed-unitary
decomposition of length at most `5`. -/
private lemma opSys_dim_four_diag_le_five {d : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hmu : IsMixedUnitaryChannel Φ)
    (hr : choiRank Φ = 3)
    (hs : operatorSystemDim Φ = 4)
    (h1L : (1 : Matrix (Fin d) (Fin d) ℂ) ∈ krausSubspace Φ)
    (hdiagL : ∀ X ∈ krausSubspace Φ, ∀ i j : Fin d, i ≠ j → X i j = 0) :
    ∃ M : ℕ, M ≤ 5 ∧ HasMixedUnitaryDecomp Φ M := by
  classical
  rcases hmu with ⟨M₀, w, D, hw_pos, hw_sum, hD_unit, hΦ⟩
  have hcrL : Module.finrank ℂ (krausSubspace Φ) = 3 := by
    rw [← choiRank_eq_finrank_krausSubspace ⟨w, D, hw_pos, hw_sum, hD_unit, hΦ⟩, hr]
  rcases exists_diag_basis_three (krausSubspace Φ) hcrL hdiagL with
    ⟨idx, E, hE_mem, hE_idx, hE_repr, hE_span⟩
  rcases exists_diag_fourth_row hs h1L hdiagL hE_mem hE_idx hE_repr hE_span with
    ⟨hopSys_diag, hopSys_re_eq, hfin_ker, hQ_idx, _hΨ_H₁,
      i₃, σ, η, hΨ_of_four, hσ0, hσ1, hη_norm, hη_mul, hη_star_mul⟩
  have ha : 0 < ‖E (σ 0) i₃ i₃‖ := norm_pos_iff.mpr hσ0
  have hb : 0 < ‖E (σ 1) i₃ i₃‖ := norm_pos_iff.mpr hσ1
  have hc : 0 ≤ ‖E (σ 2) i₃ i₃‖ := norm_nonneg _
  have hDk_mem : ∀ k : Fin M₀, D k ∈ krausSubspace Φ := fun k => by
    rw [krausSubspace_eq_span_range hw_pos hΦ]; exact Submodule.subset_span ⟨k, rfl⟩
  have hex_p : ∀ k : Fin M₀, ∃ p : ℂ × ℂ,
      (‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧
        ‖(‖E (σ 0) i₃ i₃‖ : ℂ) + (‖E (σ 1) i₃ i₃‖ : ℂ) * p.1 + (‖E (σ 2) i₃ i₃‖ : ℂ) * p.2‖ = 1) ∧
      torusAtom σ η p =
        Matrix.vecMulVec (fun r => D k (idx r) (idx r)) (star (fun r => D k (idx r) (idx r))) :=
    fun k => exists_torus_point_of_diag_unitary (hD_unit k) (hdiagL (D k) (hDk_mem k))
      (hE_repr (D k) (hDk_mem k)) hη_norm hη_mul hη_star_mul
  choose p hp_mem hp_atom using hex_p
  have hatom_one : ∀ q : ℂ × ℂ,
      (‖q.1‖ = 1 ∧ ‖q.2‖ = 1 ∧
        ‖(‖E (σ 0) i₃ i₃‖ : ℂ) + (‖E (σ 1) i₃ i₃‖ : ℂ) * q.1 + (‖E (σ 2) i₃ i₃‖ : ℂ) * q.2‖ = 1) →
      ∀ i : Fin d, hermInner (diagQ E i) (torusAtom σ η q) = 1 := by
    intro q ⟨hq1, hq2, hq3⟩ i
    have hUq := torusCoord_isUnitary hopSys_diag hopSys_re_eq hQ_idx hΨ_of_four hη_norm hη_mul
      hq1 hq2 hq3
    have hop_q : opSysMap E (torusAtom σ η q) = 1 := by
      rw [torusAtom, opSysMap_vecMulVec]; exact hUq.2
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (M i i).re) hop_q
    rw [hopSys_re_eq ⟨torusAtom σ η q, torusAtom_mem_herm σ η q⟩ i, Complex.ofReal_re] at h
    simpa using h
  rcases fenchel_bunt_reduce_torus_atoms ha hb hc hfin_ker hatom_one hw_pos hw_sum hp_mem with
    ⟨K, w', p', hK_le, hw'_pos, hw'_sum, hp'_mem, hmat_eq⟩
  refine ⟨K, hK_le, w', fun i => ∑ r : Fin 3, torusCoord σ η (p' i) r • E r, hw'_pos, hw'_sum,
    fun i => torusCoord_isUnitary hopSys_diag hopSys_re_eq hQ_idx hΨ_of_four hη_norm hη_mul
      (hp'_mem i).1 (hp'_mem i).2.1 (hp'_mem i).2.2, ?_⟩
  intro X
  rw [hΦ X]
  have hexpand : ∀ (N : ℕ) (wt : Fin N → ℝ) (cs : Fin N → Fin 3 → ℂ),
      ∑ k : Fin N, (wt k : ℂ) • ((∑ r : Fin 3, cs k r • E r) * X * (∑ s : Fin 3, cs k s • E s)ᴴ) =
        ∑ r : Fin 3, ∑ s : Fin 3,
          ((∑ k : Fin N, wt k • Matrix.vecMulVec (cs k) (star (cs k))) r s) • (E r * X * (E s)ᴴ) := by
    intro N wt cs
    calc ∑ k : Fin N, (wt k : ℂ) • ((∑ r, cs k r • E r) * X * (∑ s, cs k s • E s)ᴴ)
        = ∑ k : Fin N, ∑ r : Fin 3, ∑ s : Fin 3,
            ((wt k : ℂ) * (cs k r * star (cs k s))) • (E r * X * (E s)ᴴ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
            Finset.mul_sum, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          congr 1; ring
      _ = ∑ r : Fin 3, ∑ s : Fin 3, ∑ k : Fin N,
            ((wt k : ℂ) * (cs k r * star (cs k s))) • (E r * X * (E s)ᴴ) := by
          calc ∑ k, ∑ r, ∑ s, _ = ∑ r, ∑ k, ∑ s, _ := Finset.sum_comm
            _ = ∑ r, ∑ s, ∑ k, _ := Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r : Fin 3, ∑ s : Fin 3,
            ((∑ k : Fin N, wt k • Matrix.vecMulVec (cs k) (star (cs k))) r s) • (E r * X * (E s)ᴴ) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_smul]
          congr 1
          simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
            Matrix.vecMulVec_apply, Pi.star_apply]
  have h1 : ∑ k : Fin M₀, (w k : ℂ) • (D k * X * (D k)ᴴ) =
      ∑ r : Fin 3, ∑ s : Fin 3, ((∑ k : Fin M₀, w k • torusAtom σ η (p k)) r s) • (E r * X * (E s)ᴴ) := by
    have ha := hexpand M₀ w (fun k r => D k (idx r) (idx r))
    have hb : ∀ k : Fin M₀, D k * X * (D k)ᴴ =
        (∑ r : Fin 3, D k (idx r) (idx r) • E r) * X * (∑ s : Fin 3, D k (idx s) (idx s) • E s)ᴴ :=
      fun k => by rw [hE_repr (D k) (hDk_mem k)]
    have hsum :
        (∑ k : Fin M₀, w k • Matrix.vecMulVec (fun r => D k (idx r) (idx r))
          (star (fun r => D k (idx r) (idx r)))) =
        ∑ k : Fin M₀, w k • torusAtom σ η (p k) :=
      Finset.sum_congr rfl fun k _ => by rw [hp_atom k]
    simp_rw [hb]
    rw [ha, hsum]
  have h2 := hexpand K w' (fun i => torusCoord σ η (p' i))
  rw [h1, h2]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
    change ((∑ k : Fin M₀, w k • torusAtom σ η (p k)) r s) • _ =
      ((∑ i : Fin K, w' i • torusAtom σ η (p' i)) r s) • _
    rw [hmat_eq]

/-! ### Part 3: Theorem 5 (`choi_rank_three_opSys_dim_four_le_five`) -/

/-- Theorem 5 (Critical operator-system dimension `s = 4`):
Every mixed-unitary channel `Φ` on `M_d(ℂ)` with Choi rank `3` and operator-system
dimension `4` admits a mixed-unitary decomposition of length at most `5`. -/
theorem choi_rank_three_opSys_dim_four_le_five
    {d : ℕ} (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hmu : IsMixedUnitaryChannel Φ)
    (hr : choiRank Φ = 3)
    (hs : operatorSystemDim Φ = 4) :
    ∃ M : ℕ, M ≤ 5 ∧ HasMixedUnitaryDecomp Φ M := by
  classical
  -- Step 1: Normalize Φ via left unitary multiplication so 1 ∈ krausSubspace Φ'
  rcases exists_normalized_decomp hmu with
    ⟨U₀, _hU₀, h1_mem, hcr_eq, hos_eq, hdec_iff, M₀, w, U_fam, hw_pos, hw_sum, hU_fam, h1_in, hΦ'⟩
  let Φ' := leftMulChannel U₀ Φ
  have hmu' : IsMixedUnitaryChannel Φ' := ⟨M₀, w, U_fam, hw_pos, hw_sum, hU_fam, hΦ'⟩
  have hr' : choiRank Φ' = 3 := hcr_eq.trans hr
  have hs' : operatorSystemDim Φ' = 4 := hos_eq.trans hs
  have hspan_U : krausSubspace Φ' = Submodule.span ℂ (Set.range U_fam) :=
    krausSubspace_eq_span_range hw_pos hΦ'
  have hdim_U : Module.finrank ℂ (Submodule.span ℂ (Set.range U_fam)) = 3 := by
    rw [← hspan_U, ← choiRank_eq_finrank_krausSubspace ⟨w, U_fam, hw_pos, hw_sum, hU_fam, hΦ'⟩, hr']
  rcases exists_unitary_basis_three hU_fam h1_in hdim_U with
    ⟨U, V, hU, hV, hli_UV, hspan_UV⟩
  have hspanL : Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), U, V} : Set _) = krausSubspace Φ' :=
    hspan_UV.trans hspan_U.symm
  have hUL : U ∈ krausSubspace Φ' := hspanL ▸ Submodule.subset_span (by simp)
  have hVL : V ∈ krausSubspace Φ' := hspanL ▸ Submodule.subset_span (by simp)
  -- Helper: finish from commutation U * V = V * U via simultaneous diagonalization
  have finish_comm : U * V = V * U → ∃ M : ℕ, M ≤ 5 ∧ HasMixedUnitaryDecomp Φ M := by
    intro hcomm
    rcases exists_unitary_simul_diag_two U V hU hV hcomm with
      ⟨W, μ, ν, hW, _, _, hU_diag, hV_diag⟩
    let Φ'' := conjChannel W Φ'
    have hmu'' : IsMixedUnitaryChannel Φ'' :=
      ⟨M₀, (hasMixedUnitaryDecomp_conjChannel_iff hW).mpr ⟨w, U_fam, hw_pos, hw_sum, hU_fam, hΦ'⟩⟩
    have hr'' : choiRank Φ'' = 3 := (choiRank_conjChannel hW hmu').trans hr'
    have hs'' : operatorSystemDim Φ'' = 4 := (operatorSystemDim_conjChannel hW hmu').trans hs'
    have h1'' : (1 : Matrix (Fin d) (Fin d) ℂ) ∈ krausSubspace Φ'' := by
      rw [krausSubspace_conjChannel hW ⟨w, U_fam, hw_pos, hw_sum, hU_fam, hΦ'⟩]
      refine ⟨1, h1_mem, ?_⟩
      change Wᴴ * 1 * W = 1
      rw [Matrix.mul_one, hW.2]
    have hdiag'' : ∀ X ∈ krausSubspace Φ'', ∀ i j : Fin d, i ≠ j → X i j = 0 := by
      intro X hX i j hij
      rw [krausSubspace_conjChannel hW ⟨w, U_fam, hw_pos, hw_sum, hU_fam, hΦ'⟩] at hX
      rcases hX with ⟨Y, hY, rfl⟩
      rw [← hspanL] at hY
      have hrange : ({(1 : Matrix (Fin d) (Fin d) ℂ), U, V} : Set _) =
          Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), U, V ] := by
        ext A; constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        · rintro ⟨k, rfl⟩; fin_cases k <;> simp
      rw [hrange] at hY
      change Y ∈ Submodule.span ℂ (Set.range ![ (1 : Matrix (Fin d) (Fin d) ℂ), U, V ]) at hY
      rw [Submodule.mem_span_range_iff_exists_fun] at hY
      rcases hY with ⟨c, hc⟩
      have hYeq : Y = c 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + c 1 • U + c 2 • V := by
        simpa [Fin.sum_univ_three] using hc.symm
      change (Wᴴ * Y * W) i j = 0
      rw [hYeq]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hW.2, hU_diag, hV_diag, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij, mul_zero, add_zero]
    rcases opSys_dim_four_diag_le_five hmu'' hr'' hs'' h1'' hdiag'' with ⟨M, hM_le, hM_dec⟩
    exact ⟨M, hM_le, (hdec_iff M).mp ((hasMixedUnitaryDecomp_conjChannel_iff hW).mp hM_dec)⟩
  -- Step 2: Diagonalize U and V individually to inspect their distinct eigenvalue counts
  rcases exists_unitary_diag_of_isUnitary U hU with ⟨W_U, μ_U, hWU, hμU, hdiagU⟩
  by_cases hU3 : 3 ≤ (Finset.univ.image μ_U).card
  · exact finish_comm (comm_of_three_distinct_eigs hU hV hWU hμU hdiagU hU3 h1_mem hUL hVL hs')
  · rcases exists_unitary_diag_of_isUnitary V hV with ⟨W_V, μ_V, hWV, hμV, hdiagV⟩
    by_cases hV3 : 3 ≤ (Finset.univ.image μ_V).card
    · exact finish_comm (comm_of_three_distinct_eigs hV hU hWV hμV hdiagV hV3 h1_mem hVL hUL hs').symm
    · -- Both U and V have ≤ 2 distinct eigenvalues, hence yield orthogonal projections P, Q
      have hU_not_sc : ∀ c : ℂ, U ≠ c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        intro c hc
        have h0 := Fintype.linearIndependent_iff.mp hli_UV ![-c, 1, 0] (by
          simp [Fin.sum_univ_three, hc])
        exact one_ne_zero (h0 1)
      have hV_not_sc : ∀ c : ℂ, V ≠ c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        intro c hc
        have h0 := Fintype.linearIndependent_iff.mp hli_UV ![-c, 0, 1] (by
          simp [Fin.sum_univ_three, hc])
        exact one_ne_zero (h0 2)
      rcases two_eigs_gives_proj hWU hdiagU hU_not_sc (by omega) with
        ⟨P, lam1, lam2, hlam_ne, hPh, hPp, hU_P, hP_U⟩
      rcases two_eigs_gives_proj hWV hdiagV hV_not_sc (by omega) with
        ⟨Q, κ₁, κ₂, hκ_ne, hQh, hQp, hV_Q, hQ_V⟩
      by_cases hcommPQ : P * Q = Q * P
      · apply finish_comm
        rw [hU_P, hV_Q]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, hcommPQ]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      · -- Noncommuting projections P, Q: apply opSys_dim_four_noncomm_le_three
        have hli_PQ : LinearIndependent ℂ ![ (1 : Matrix (Fin d) (Fin d) ℂ), P, Q ] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have hg' : g 0 • (1 : Matrix (Fin d) (Fin d) ℂ) + g 1 • P + g 2 • Q = 0 := by
            simpa [Fin.sum_univ_three] using hg
          have hcomb : (g 0 - g 1 * (lam1 - lam2)⁻¹ * lam2 - g 2 * (κ₁ - κ₂)⁻¹ * κ₂) •
                (1 : Matrix (Fin d) (Fin d) ℂ) +
              (g 1 * (lam1 - lam2)⁻¹) • U + (g 2 * (κ₁ - κ₂)⁻¹) • V = 0 := by
            rw [hP_U, hQ_V] at hg'
            ext i j
            have h0 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hg'
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
              Matrix.zero_apply] at h0 ⊢
            linear_combination h0
          have h0 := Fintype.linearIndependent_iff.mp hli_UV
            ![g 0 - g 1 * (lam1 - lam2)⁻¹ * lam2 - g 2 * (κ₁ - κ₂)⁻¹ * κ₂,
              g 1 * (lam1 - lam2)⁻¹, g 2 * (κ₁ - κ₂)⁻¹]
            (by simpa [Fin.sum_univ_three] using hcomb)
          have hlam_inv : (lam1 - lam2)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hlam_ne)
          have hκ_inv : (κ₁ - κ₂)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hκ_ne)
          have hg1 : g 1 = 0 := (mul_eq_zero.mp (h0 1)).resolve_right hlam_inv
          have hg2 : g 2 = 0 := (mul_eq_zero.mp (h0 2)).resolve_right hκ_inv
          have hg0 : g 0 = 0 := by
            have e0 := h0 0
            simp only [Matrix.cons_val_zero, hg1, hg2, zero_mul, sub_zero] at e0
            exact e0
          intro k; fin_cases k <;> assumption
        have hspan_PQ : Submodule.span ℂ ({(1 : Matrix (Fin d) (Fin d) ℂ), P, Q} : Set _) =
            krausSubspace Φ' := by
          rw [← hspanL]
          apply le_antisymm
          · rw [Submodule.span_le]
            rintro A (rfl | rfl | rfl)
            · exact Submodule.subset_span (by simp)
            · rw [hP_U]
              exact Submodule.smul_mem _ _ (Submodule.sub_mem _
                (Submodule.subset_span (by simp))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
            · rw [hQ_V]
              exact Submodule.smul_mem _ _ (Submodule.sub_mem _
                (Submodule.subset_span (by simp))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
          · rw [Submodule.span_le]
            rintro A (rfl | rfl | rfl)
            · exact Submodule.subset_span (by simp)
            · rw [hU_P]
              exact Submodule.add_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            · rw [hV_Q]
              exact Submodule.add_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        rcases opSys_dim_four_noncomm_le_three hmu' hPh hPp hQh hQp hcommPQ hli_PQ hspan_PQ hs' with
          ⟨M, hM_le, hM_dec⟩
        exact ⟨M, by omega, (hdec_iff M).mp hM_dec⟩

end MaximumMixedUnitaryRankChoiThree
