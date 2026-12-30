# Exact maximum mixed-unitary rank N_max(3) = 5 at Choi rank 3

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization proving unconditionally that the exact maximum mixed-unitary rank over all finite-dimensional mixed-unitary quantum channels of Choi rank 3 is `N_max(3) = 5`.

- **Companion page:** <https://mathdiscoveries.org/results/maximum-mixed-unitary-rank-choi-three>
- **Status:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.
- **Coverage:** Eight theorem signatures are specified as placeholders in `Challenge.lean` alongside `comparator.json`. `Solution.lean` and the `MaximumMixedUnitaryRankChoiThree` proof library prove all 8 of 8 compared theorems unconditionally with zero external citation hypotheses, zero `sorry`, zero `native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only.

## Compared Theorems (`Challenge.lean` / `comparator.json`)

| ID | Lean Declaration | Summary | External Hypotheses |
|---|---|---|---|
| `C01` | `MaximumMixedUnitaryRankChoiThree.mixed_unitary_rank_le_sq_sub_opSys_add_one` | Girard et al. Theorem 3: every mixed-unitary channel satisfies `r ≤ s ≤ r^2` and has some mixed-unitary decomposition of length `M ≤ r^2 - s + 1`. | None |
| `C02` | `MaximumMixedUnitaryRankChoiThree.choi_rank_three_opSys_dim_three` | Girard et al. Theorem 5 at `r = 3`: every mixed-unitary channel `Φ` with `r = 3` and `s = 3` satisfies `IsMixedUnitaryRank Φ 3`. | None |
| `C03` | `MaximumMixedUnitaryRankChoiThree.fenchel_bunt_path_connected` | Fenchel–Bunt theorem: `A ⊆ ℝ^n` (`n ≥ 1`) covered by `≤ n` path-connected subsets reduces finite positive convex combinations to `≤ n` terms. | None |
| `C04` | `MaximumMixedUnitaryRankChoiThree.torus_modulus_locus_covered_by_five` | Torus locus `{(z, w) ∈ 𝕋² : \|a + b z + c w\| = 1}` (`a, b > 0`, `c ≥ 0`) is covered by `≤ 5` path-connected subsets. | None |
| `C05` | `MaximumMixedUnitaryRankChoiThree.choi_rank_three_opSys_dim_four_le_five` | Critical `s = 4` case: every Choi-rank-3 mixed-unitary channel with `s = 4` admits a decomposition of length `≤ 5`. | None |
| `C06` | `MaximumMixedUnitaryRankChoiThree.choi_rank_three_mixed_unitary_rank_le_five` | Universal bound: every finite-dimensional mixed-unitary channel of Choi rank 3 has exact mixed-unitary rank `N` with `3 ≤ N ≤ 5`. | None |
| `C07` | `MaximumMixedUnitaryRankChoiThree.choi_rank_three_witness_rank_five` | Existence of a mixed-unitary channel on `M_6(ℂ)` (`d = 6`) of Choi rank 3 with exact mixed-unitary rank 5 (proved in `LowerBound.lean` via a self-contained MUB Schur-channel construction). | None |
| `C08` | `MaximumMixedUnitaryRankChoiThree.exact_maximum_mixed_unitary_rank_choi_three` | Exact maximum `N_max(3) = 5` across all finite dimensions `d : ℕ`. | None |

## Module Map

- `Challenge.lean` — Palomar challenge file (9 specification definitions + 8 theorem signatures with `sorry`).
- `Solution.lean` — Thin re-export of `MaximumMixedUnitaryRankChoiThree` discharging all 8 theorems.
- `comparator.json` — Palomar Comparator specification listing all 8 theorems and the 3 standard axioms.
- `MaximumMixedUnitaryRankChoiThree/Defs.lean` — Core channel, Choi rank, mixed-unitary rank, Kraus subspace, and operator-system definitions.
- `MaximumMixedUnitaryRankChoiThree/ChannelBasics.lean` — Unitary symmetries, Choi rank basics, and `C01`.
- `MaximumMixedUnitaryRankChoiThree/SpectralTools.lean` — Unitary diagonalization, simultaneous diagonalization, trace-zero conjugation, and spectral eigenprojectors.
- `MaximumMixedUnitaryRankChoiThree/FenchelBunt.lean` — Continuous path-contraction proof of `C03`.
- `MaximumMixedUnitaryRankChoiThree/TorusLocus.lean` — Branch parametrization and cover by at most five path-connected subsets (`C04`).
- `MaximumMixedUnitaryRankChoiThree/OpSysDimThree.lean` — `s = 3` operator-system reduction (`C02`).
- `MaximumMixedUnitaryRankChoiThree/OpSysDimFourNoncomm.lean` — Noncommuting `s = 4` involution analysis (`N ≤ 3`).
- `MaximumMixedUnitaryRankChoiThree/OpSysDimFour.lean` — Commuting `s = 4` simultaneous-diagonalization + Fenchel–Bunt reduction (`C05`).
- `MaximumMixedUnitaryRankChoiThree/LowerBound.lean` — Self-contained `d = 6` MUB Schur-channel construction proving the existence theorem `C07`.
- `MaximumMixedUnitaryRankChoiThree/Main.lean` — Assembly of `C06` and `C08`.
- `MaximumMixedUnitaryRankChoiThree/Verify.lean` — `#check` and `#print axioms` audit for 78 explicitly listed library declarations (9 specification definitions, 8 compared theorems, and 61 supporting declarations outside `Sanity.lean`).
- `MaximumMixedUnitaryRankChoiThree/Sanity.lean` — 24 affirmative, negative, and non-vacuity witness theorems against `Challenge.lean`.

## Prior Work

- M. Girard, D. Leung, J. Levick, C.-K. Li, V. Paulsen, Y. T. Poon, and J. Watrous, *On the mixed-unitary rank of quantum channels*, Commun. Math. Phys. 394 (2022), 919–951, https://arxiv.org/abs/2003.14405 (`arXiv:2003.14405`). `C01` formalizes Theorem 3 ($N \le r^2 - s + 1$), and `C02` formalizes Theorem 5 ($N = r$ for $s \le 3$) at $r = s = 3$. `C07` adapts, at $p = 3$, the $p + 1$ mutually unbiased bases in prime dimension $p$ that this paper quotes from Ivanović just before Example 17. The paper also proves $N \le 6$ at $r = 3$ (Corollary 7).
- M. Girard and J. Levick, *Twirling channels have minimal mixed-unitary rank*, https://arxiv.org/abs/2005.07056 (`arXiv:2005.07056`, 2020). Proves group twirling channels attain $N = r$ (abstract checked).
- Z. He, *Nonsaturation of the mixed-unitary rank bound*, https://doi.org/10.5281/zenodo.25145439 (2026-12-13). Proves $N \le r^2 - r$ for all $r \ge 2$ without determining the exact rank-only maximum.
- J. McBee, *The complex cut body on four labels*, https://doi.org/10.5281/zenodo.25158062 (2026-12-13). Proves every $4 \times 4$ toroidal correlation matrix has toroidal rank at most $4$.
- I. D. Ivanović (indexed in Crossref as I. D. Ivonovic), *Geometrical description of quantal state determination*, J. Phys. A: Math. Gen. 14 (1981), 3241–3245, https://doi.org/10.1088/0305-4470/14/12/019 (DOI `10.1088/0305-4470/14/12/019`). `C07` adapts this work's $p + 1$ mutually unbiased bases in prime dimension $p$, as quoted in Klappenecker and Roetteler, Theorem 2, at $p = 3$ for the self-contained $d = 6$ witness. They credit the case of prime dimension to this paper. The original was not read.
- Andreas Klappenecker and Martin Roetteler, *Constructions of Mutually Unbiased Bases*, `arXiv:quant-ph/0309120v1` (2003). Theorem 2 states these vectors for powers of odd primes, and Example 1 lists the bases in dimension 3. Read in full. `sources/references-checked.md` quotes both places.
- W. Fenchel, *Über Krümmung und Windung geschlossener Raumkurven*, Math. Ann. 101 (1929), 238–252, https://doi.org/10.1007/BF01454836 (DOI `10.1007/BF01454836`); L. N. H. Bunt, *Bijdrage tot de theorie der convexe puntverzamelingen*, PhD thesis, University of Groningen (1934). Classical connectedness refinement of Carathéodory's theorem. Fenchel (Section 2) proves it for bounded closed connected sets in three-dimensional space. `C03` adapts the statement to sets in $\mathbb{R}^n$ ($n \ge 1$) covered by at most $n$ path-connected subsets of the set, with another argument. The form for sets in $\mathbb{R}^n$ with at most $n$ connected components is attributed to Bunt. `C03` independently proves a special case of that form, because a set with such a cover has at most $n$ connected components. The thesis was not read, so nothing is claimed about its proof.
- T. B. Hughes, *Quadratic Mixed-Unitary Rank $p^2 - 2p + 2$ for Odd-Prime Schur Channels* (companion manuscript and Lean 4 formalization `SchurMixedUnitaryRank`, December 2026). Establishes the odd-prime MUB Schur lower-bound family $N = p^2 - 2p + 2$ (conditional on Haagerup's cyclic $p$-root finiteness for $p \ge 5$, unconditional at $p = 3$), including the $p = 3$, $d = 6$, $r = 3$, $N = 5$ witness. `C07` uses this construction: `LowerBound.lean` proves the $p = 3$ witness again with zero external Lean imports beyond Mathlib.

## Build & Verify

```sh
lake build Challenge MaximumMixedUnitaryRankChoiThree Solution
lake env lean MaximumMixedUnitaryRankChoiThree/Verify.lean
lake env lean MaximumMixedUnitaryRankChoiThree/Sanity.lean
```

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
