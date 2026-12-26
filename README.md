# Oh-Schmitt-Wang Queens Placement on (4k+3)-Boards: All-k Lonely-Queen Exclusion and Exact (2k+1) Doubled-Line Structure via Closed-Form Nullstellensatz

Pure core Lean 4 (zero Mathlib imports) formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/queens-placement-4k-plus-3
- **Repository:** https://github.com/mathdiscoveries/queens-placement-4k-plus-3
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

`Challenge.lean` holds the intentional Palomar Comparator `sorry` placeholders for the 16 compared theorem statements, while `Solution.lean` and the audited library (`QueensPlacement4kPlus3/`) contain zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Quot.sound`, `Classical.choice`). Palomar Comparator checks `Solution.lean` against `Challenge.lean` after submission.

In `QueensPlacement4kPlus3/Sanity.lean`, the nonvacuity witnesses for the five placement theorems (`good_placement_dichotomy`, `good_placement_classification`, `uncovered_grid`, `nica_relations`, and `size_4k2_centred`) all use the four-corner good placement `corners_good` on the `3 x 3` board (`k = 0`, `|Q| = 4 = 4k + 4`); they establish satisfiability of the explicit `IsGood k Q` premise only (satisfying the large-placement alternative `4k + 3 < Q.length` in the first four theorems and bypassing `Q.length = 4k + 2` in `size_4k2_centred`) and do not supply an example in the advertised small-size cases `|Q| <= 4k + 3` or `|Q| = 4k + 2`.

## Prior Work and Antecedents

- **S. Oh, J. R. Schmitt, and X. Wang**, *"Repeatedly applying the Combinatorial Nullstellensatz for Zero-sum Grids to Martin Gardner's minimum no-3-in-a-line problem"* (`https://doi.org/10.1016/j.ejc.2024.104095`, `https://arxiv.org/abs/2401.03119`, *Eur. J. Combin.* 125 (2025), 104095) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Proven bound `m_3(4k+1) >= 4k+2` (`k >= 1`), Table 1 values, and §4.2 obstruction sketch for `4k+3`.
- **N. Alon**, *"Combinatorial Nullstellensatz"* (`https://doi.org/10.1017/S0963548398003411`, *Combin. Probab. Comput.* 8 (1999), no. 1–2, 7–29) — Full-text PDF read. Classical Combinatorial Nullstellensatz non-vanishing monomial theorem over arbitrary grids.
- **M. Lasoń**, *"A generalization of Combinatorial Nullstellensatz"* (`https://doi.org/10.37236/481`, *Electron. J. Combin.* 17 (2010), no. 1, #N32) — Full-text PDF read. Explicit weighted Lagrange grid formula underlying the zero-Mathlib `Nullstellensatz` layer.
- **R. N. Karasev and F. V. Petrov**, *"Partitions of nonzero elements of a finite field into pairs"* (`https://doi.org/10.1007/s11856-012-0020-5`, `https://arxiv.org/abs/1005.1177`, *Israel J. Math.* 192 (2012), no. 1, 143–156) — Full-text PDF read. Discrete Lagrange weight and explicit coefficient formula for multivariate polynomials on grids.
- **A. S. Cooper, O. Pikhurko, J. R. Schmitt, and G. S. Warrington**, *"Martin Gardner's minimum no-3-in-a-line problem"* (`https://doi.org/10.4169/amer.math.monthly.121.03.213`, `https://arxiv.org/abs/1206.5350`, *Amer. Math. Monthly* 121 (2014), no. 3, 213–221) — Full-text PDF read. Proven lower bound `m_3(n) >= n - [n = 3 mod 4]` via Combinatorial Nullstellensatz.
- **B. Nica**, *"Polynomials over structured grids"* (`https://doi.org/10.1017/S0963548322000232`, `https://arxiv.org/abs/2110.05616`, *Combin. Probab. Comput.* 32 (2023), no. 2, 284–298) — Full-text PDF read. Zero-sum and structured-grid extensions of Alon's Coefficient Theorem (excess degree 1).
- **O. Aichholzer, D. Eppstein, and E.-M. Hainzl**, *"Geometric dominating sets—a minimum version of the no-three-in-line problem"* (`https://doi.org/10.1016/j.comgeo.2022.101913`, `https://arxiv.org/abs/2203.13170`, *Comput. Geom.* 108 (2023), 101913) — Full-text PDF read. Related minimum no-3-in-a-line dominating variants in Euclidean grid geometry.
- **G. Di Stefano, S. Klavžar, A. Krishnakumar, J. Tuite, and I. G. Yero**, *"Lower general position sets in graphs"* (`https://doi.org/10.7151/dmgt.2542`, `https://arxiv.org/abs/2306.09965`, *Discuss. Math. Graph Theory* 45 (2025), no. 2) — Full-text PDF read. Graph-theoretic lower general position generalization of Gardner's minimal placement problem.
- **Ullas Chandran S. V., S. Klavžar, and J. Tuite**, *"The General Position Problem: A Survey"* (`https://arxiv.org/abs/2501.19385`, 2026) — Full-text PDF read. Survey recording the queens no-3-in-a-line class `n = 3 mod 4` open at `n - 1`.
- **Wei Cao**, *"Refinements of Combinatorial Nullstellensatz via polynomial supports"* (`https://doi.org/10.1016/j.dam.2026.01.025`, Discrete Appl. Math. 385 (2026), 62-64) — Background on the tool: replaces the nullity of Nica by the support of the polynomial to refine the Combinatorial Nullstellensatz. It cites Nica and the paper of Oh, Schmitt and Wang. Nothing here uses it. Not opened: the full text is not open access. Its abstract and zbMATH record announce refinements of the Combinatorial Nullstellensatz and nothing on queens placements or on boards of size 4k+3, so it is not taken to contain the results here. Whether the text mentions queens placements was not checked.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
