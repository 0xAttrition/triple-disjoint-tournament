# Order-18 Tournament with Mutually Disjoint Banks, Slater, and Copeland Sets

A self-contained, zero-Mathlib Lean 4 formalization proving the existence of a tournament of **order 18** whose **Banks set**, **Slater set**, and **Copeland set** are all nonempty and mutually pairwise disjoint.

This improves the upper bound from the previously published construction of **order 139** by Laffond & Laslier (1991) (*Social Choice and Welfare* 8(4):365-369, cited in Brandt & Grundbacher, *Social Choice and Welfare*, May 2025, `arXiv:2308.01881v3`, Footnote 1) down to **order 18** (7.7x smaller).

For context on the bounds in Social Choice theory:
- Disjoint Banks and Copeland requires at least **13** vertices (Moulin 1986; minimality proved by Hudry 1999).
- Disjoint Banks and Slater is known down to **14** vertices (Ostergard & Vaskelainen 2010; lower bound 11).
- All three pairwise disjoint simultaneously is now known to exist at **18** vertices, narrowing the exact minimum order to the interval **[13, 18]** (we do not prove 18 is minimal; whether 14, 15, 16, or 17 is achievable remains open).

## Result (`TripleDisjoint.lean`)

We construct an explicit tournament `T18` on `Fin 18` such that:
- **Copeland set:** `CO(T18) = {1}` (unique maximum out-degree `11`, vs. `<= 10` for all other vertices).
- **Slater set:** `SL(T18) = {0}` (unique top element of minimum-upset rankings: optimal upsets = `37`, vs. `>= 38` for every linear ordering starting with any vertex `v != 0`).
- **Banks set:** `2 in BA(T18)` (witnessed by the inclusion-maximal transitive subtournament `{0, 2, 3, 8, 16, 17}` with top `2`), while `0 not in BA(T18)` and `1 not in BA(T18)`. (In total `|BA(T18)| = 12`.)

### Additional Tournament Solutions on `T18` (Computed in Python)

- **Bipartisan set (`BP`):** `{1, 3, 6, 9, 10, 12, 13, 14, 15, 16, 17}` (11 vertices; unique Nash equilibrium weights `1/23` on `{1, 3, 9, 10, 12, 16}`, `3/23` on `17`, `7/23` on `6`, and `7/69` on `{13, 14, 15}`, verified in exact rational arithmetic). `BP(T18)` is disjoint from `SL(T18)` (`0` has payoff `-1/23`), intersects `CO(T18)` at `{1}`, and satisfies `BP subset UC`.
- **Uncovered set (`UC`):** `BA union SL union CO` (14 vertices; `{0}` and `{1}` are uncovered).
- **Top cycle (`TC`):** all 18 vertices (strongly connected).

## Construction and Proof Architecture

`T18` is the modular composition `Q11[M_0, ..., M_10]` of an 11-vertex quotient tournament `Q11` with module sizes `w = [1, 1, 1, 1, 2, 2, 1, 4, 3, 1, 1]` (near-regular internal blocks):

1. **Copeland (`TripleDisjoint/CopelandBanks.lean`):** Direct finite verification of all 18 out-degrees.
2. **Banks (`TripleDisjoint/CopelandBanks.lean`):**
   - `2 in BA(T18)` via an explicit inclusion-maximal transitive subtournament.
   - `0 not in BA(T18)` and `1 not in BA(T18)` via a general modular-projection theorem: any maximal transitive subtournament of `T18` with top in module `k` projects to a transitive subtournament of `Q11` with top `k` that cannot be dominated by any vertex of `Q11`. Checking all subsets of `out_{Q11}(0)` (16 subsets) and `out_{Q11}(1)` (32 subsets) rules out both.
3. **Slater (`TripleDisjoint/SlaterDP.lean` and `TripleDisjoint/Slater.lean`):**
   - **Upper bound (`37`):** Explicit linear ordering `ord0` with top `0` and `upsets T18 ord0 = 37`.
   - **Modular Slater Collapse:** For any strict linear order on `T18`, collapsing each module `M_i` to a vertex minimizing its external upset cost does not increase total upsets, preserves previously collapsed contiguous blocks, and either strictly drops upsets by at least 1 or places the starting module `M_k` contiguously at the front.
   - **Internal lower bound (`>= 2`):** Block 7 contains the 3-cycle `(9, 10, 12)` and block 8 contains the 3-cycle `(13, 14, 15)`. Any linear ordering incurs at least 1 upset on each cycle.
   - **Quotient lower bound (`>= 35`, and `>= 36` if starting with `k != 0`):** A 2,048-entry Held-Karp dynamic programming certificate for weighted Slater on `(Q11, w)` is verified directly in the Lean 4 kernel (no `native_decide`), combined with strong induction over bitmasks.

## Verification

Requires Lean `v4.36.0` (pinned in `lean-toolchain`). No Mathlib download is needed; a clean cold build takes ~13 seconds:

```bash
lake clean
lake build
```

Verify axioms of the main theorems:

```bash
lake env lean --stdin <<'EOF'
import Solution
#print axioms TripleDisjoint.exists_triple_disjoint_tournament_order_18
#print axioms TripleDisjoint.T18_triple_disjoint_strong
EOF
```

Expected output:

```text
'TripleDisjoint.exists_triple_disjoint_tournament_order_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleDisjoint.T18_triple_disjoint_strong' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AI-Assisted Disclosure

The modular weighted-quotient search, independent MILP verification, and Lean 4 formalization were developed with AI assistance. Every theorem in `TripleDisjoint` and `Solution` is mechanically verified from scratch by the Lean 4.36.0 kernel using only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero `native_decide`.
