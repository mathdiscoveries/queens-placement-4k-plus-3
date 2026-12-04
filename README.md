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

## Prior Work and Antecedents

- **S. Oh, J. R. Schmitt, and X. Wang**, *"Repeatedly applying the Combinatorial Nullstellensatz for Zero-sum Grids to Martin Gardner's minimum no-3-in-a-line problem"* (`https://doi.org/10.1016/j.ejc.2024.104095`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Proven bound m_3(4k+1) >= 4k+2 (k >= 1), Table 1 values, and §4.2 obstruction sketch for 4k+3.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
