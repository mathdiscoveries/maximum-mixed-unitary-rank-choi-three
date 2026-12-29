/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import MaximumMixedUnitaryRankChoiThree.ChannelBasics
public import MaximumMixedUnitaryRankChoiThree.OpSysDimThree
public import MaximumMixedUnitaryRankChoiThree.OpSysDimFour
public import MaximumMixedUnitaryRankChoiThree.LowerBound

/-!
# Headline Theorems: `N_max(3) = 5` (Theorems 6 & 8)

Combines all three regimes of the operator-system dimension `s = operatorSystemDim Φ`
for a Choi-rank-3 mixed-unitary quantum channel `Φ` on `M_d(ℂ)`:
- `s = 3`: exact mixed-unitary rank `3` (`choi_rank_three_opSys_dim_three`),
- `s = 4`: mixed-unitary decomposition of length `≤ 5` (`choi_rank_three_opSys_dim_four_le_five`),
- `5 ≤ s ≤ 9`: `N ≤ 3² - s + 1 ≤ 5` (`mixed_unitary_rank_le_sq_sub_opSys_add_one`),
together with the `d = 6` lower-bound witness attaining exact mixed-unitary rank `5`
(`choi_rank_three_witness_rank_five`), proving **Theorem 6** and **Theorem 8** (`N_max(3) = 5`)
100% unconditionally in pure-kernel Lean 4.
-/

@[expose] public section

namespace MaximumMixedUnitaryRankChoiThree

open scoped BigOperators Matrix

/-- Theorem 6 (Universal Choi-rank-3 upper bound):
Every mixed-unitary channel `Φ` on `M_d(ℂ)` (`d : ℕ`) of Choi rank `3` has exact
mixed-unitary rank `N` satisfying `3 ≤ N ≤ 5`. -/
theorem choi_rank_three_mixed_unitary_rank_le_five
    {d : ℕ} (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hmu : IsMixedUnitaryChannel Φ)
    (hr : choiRank Φ = 3) :
    ∃ N : ℕ, IsMixedUnitaryRank Φ N ∧ 3 ≤ N ∧ N ≤ 5 := by
  rcases exists_isMixedUnitaryRank hmu with ⟨N, hN⟩
  have h3le : 3 ≤ N := hr ▸ choiRank_le_length hN.1
  rcases mixed_unitary_rank_le_sq_sub_opSys_add_one Φ hmu with ⟨hr_le_s, _hs_le, M₁, hM₁_le, hM₁_dec⟩
  have hs_ge3 : 3 ≤ operatorSystemDim Φ := hr ▸ hr_le_s
  have hN_le5 : N ≤ 5 := by
    by_cases hs3 : operatorSystemDim Φ = 3
    · have hrank3 := choi_rank_three_opSys_dim_three Φ hmu hr hs3
      have hle3 : N ≤ 3 := hN.2 3 hrank3.1
      omega
    · by_cases hs4 : operatorSystemDim Φ = 4
      · rcases choi_rank_three_opSys_dim_four_le_five Φ hmu hr hs4 with ⟨M, hM_le, hM_dec⟩
        exact (hN.2 M hM_dec).trans hM_le
      · have hs_ge5 : 5 ≤ operatorSystemDim Φ := by omega
        have hM₁_le5 : M₁ ≤ 5 := by rw [hr] at hM₁_le; omega
        exact (hN.2 M₁ hM₁_dec).trans hM₁_le5
  exact ⟨N, hN, h3le, hN_le5⟩

/-- Theorem 8 (Exact maximum mixed-unitary rank at Choi rank three, `N_max(3) = 5`):
Across all finite dimensions `d : ℕ`, every mixed-unitary channel on `M_d(ℂ)` of Choi
rank `3` has exact mixed-unitary rank `N` with `3 ≤ N ≤ 5`, and `5` is attained in some
finite dimension `d` (with explicit `M_6(ℂ)` attainment proved separately in
`choi_rank_three_witness_rank_five`). -/
theorem exact_maximum_mixed_unitary_rank_choi_three :
    (∀ (d : ℕ) (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ),
      IsMixedUnitaryChannel Φ → choiRank Φ = 3 →
        ∃ N : ℕ, IsMixedUnitaryRank Φ N ∧ 3 ≤ N ∧ N ≤ 5) ∧
    (∃ (d : ℕ) (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ),
      IsMixedUnitaryChannel Φ ∧ choiRank Φ = 3 ∧ IsMixedUnitaryRank Φ 5) :=
  ⟨fun _ Φ hmu hr => choi_rank_three_mixed_unitary_rank_le_five Φ hmu hr,
    ⟨6, choi_rank_three_witness_rank_five⟩⟩

end MaximumMixedUnitaryRankChoiThree
