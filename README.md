# The Attrition tournament

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24909669.svg)](https://doi.org/10.5281/zenodo.24909669)

0xAttrition, 2026

An 18-vertex tournament with disjoint Banks, Slater and Copeland sets.

![The Attrition tournament](attrition.png)

A tournament is a round robin with no draws. There are several standard ways to pick its winners:

- Copeland: the players with the most wins.
- Slater: the players who come first in a ranking that contradicts as few results as possible.
- Banks: the players at the top of a transitive subtournament that cannot be extended.

Laffond and Laslier (1991) showed that these three sets can be pairwise disjoint. Their example has 139 vertices according to Brandt and Grundbacher (2025), or 75 according to earlier surveys. This repository gives one with 18 and proves it in Lean 4.

We don't know whether 18 is minimal. Banks and Copeland alone cannot be disjoint below 13 vertices (Hudry 1999), so 13 to 17 are open.

## The tournament

Row i, column j is 1 if i beats j.

```text
 0  000011110111100010
 1  100111000111111100
 2  110100001000000011
 3  100000110111100010
 4  001101110000000000
 5  001100110000000000
 6  011000011111100011
 7  011000001111100011
 8  110111000111100010
 9  001011000011011101
10  001011000001111101
11  001011000000111101
12  001011000100011101
13  101111111000001000
14  101111111000000100
15  101111111000010000
16  010011000111111100
17  110111001000011110
```

- Copeland set: {1}, with 11 wins. Nobody else has more than 10.
- Slater set: {0}. The best ranking contradicts 37 results, and any ranking with someone else on top contradicts at least 38.
- Banks set: {2, 3, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17}.

Lean proves the Copeland and Slater sets in full. For Banks it proves what the theorem needs: 2 is in, 0 and 1 are out. The full Banks set was computed in Python.

## Proof

The tournament is an 11-vertex tournament with some vertices replaced by small blocks, of sizes 1, 1, 1, 1, 2, 2, 1, 4, 3, 1, 1.

Copeland is a direct count. For Banks, any chain topped by 0 or 1 projects to the 11-vertex tournament, where some vertex always beats the whole chain, so the chain was not maximal. For Slater, moving each block together never adds contradictions. That reduces the problem to a weighted ranking of 11 vertices, which a dynamic programming table settles. Lean's kernel checks the table.

The definitions and the theorem are in `Challenge.lean`.

## Build

Needs Lean 4.36.0. Mathlib is not used.

```bash
lake build
```

The proof uses only Lean's three standard axioms.

The search and the Lean proof were done with AI (Gemini 4 Neon), and audited with a second model (Claude Opus 5.5).

## References

- G. Laffond, J.-F. Laslier. Slater's winners of a tournament may not be in the Banks set. Social Choice and Welfare 8(4) (1991), 355–363.
- O. Hudry. A smallest tournament for which the Banks set and the Copeland set are disjoint. Social Choice and Welfare 16 (1999), 137–143.
- P. Östergård, V. Vaskelainen. A tournament of order 14 with disjoint Banks and Slater sets. Discrete Applied Mathematics 158 (2010), 588–591.
- F. Brandt, F. Grundbacher. The Banks set and the bipartisan set may be disjoint. *Social Choice and Welfare* 66(2) (2026), 349–355.

## Citation

```bibtex
@misc{0xAttrition2026,
  author       = {0xAttrition},
  title        = {The Attrition Tournament: An 18-Vertex Tournament with Pairwise Disjoint Copeland, Slater, and Banks Sets},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {1.0},
  doi          = {10.5281/zenodo.24909669},
  url          = {https://doi.org/10.5281/zenodo.24909669}
}
```
