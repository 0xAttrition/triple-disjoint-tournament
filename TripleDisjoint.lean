module

public import TripleDisjoint.Defs
public import TripleDisjoint.Data
public import TripleDisjoint.CopelandBanks
public import TripleDisjoint.Slater

public section

/-!
# An Order-18 Tournament with Mutually Pairwise-Disjoint Banks, Slater, and Copeland Sets

Main theorem (`exists_triple_disjoint_tournament_order_18`):
There exists a tournament `T` of order **18** in which the **Banks set**, the **Slater set**,
and the **Copeland set** are all nonempty and mutually pairwise disjoint:
- `CO(T) = {1}` (unique Copeland winner, out-degree 11 vs. ≤ 10 for all other vertices),
- `SL(T) = {0}` (unique Slater winner, minimum 37 upsets vs. ≥ 38 for all other top vertices),
- `2 ∈ BA(T)` while `0 ∉ BA(T)` and `1 ∉ BA(T)`.

This improves the 1991 Laffond-Laslier construction (order 139 per Brandt & Grundbacher,
*Social Choice and Welfare*, May 2025, `arXiv:2308.01881v3`, Footnote 1; some earlier surveys
cite 75) down to **order 18**, narrowing the minimum order to the interval `[13, 18]`.
-/

namespace TripleDisjoint

/-- Strong form: `T18` has unique Copeland winner `1`, unique Slater winner `0`,
    and a nonempty Banks set excluding both `0` and `1`. -/
theorem T18_triple_disjoint_strong :
    (∀ v : Fin 18, InCopeland T18 v ↔ v = ⟨1, by decide⟩) ∧
    (∀ v : Fin 18, InSlater T18 (by decide) v ↔ v = ⟨0, by decide⟩) ∧
    InBanks T18 ⟨2, by decide⟩ ∧
    ¬ InBanks T18 ⟨0, by decide⟩ ∧
    ¬ InBanks T18 ⟨1, by decide⟩ :=
  ⟨copeland_unique, slater_unique, banks_has_two, banks_not_zero, banks_not_one⟩

/-- Headline existence theorem: there exists an order-18 tournament whose Banks, Slater,
    and Copeland sets are nonempty and mutually pairwise disjoint. -/
theorem exists_triple_disjoint_tournament_order_18 :
    ∃ T : Tournament 18,
      (∃ v : Fin 18, InBanks T v) ∧
      (∃ v : Fin 18, InSlater T (Nat.zero_lt_succ 17) v) ∧
      (∃ v : Fin 18, InCopeland T v) ∧
      (∀ v : Fin 18, InBanks T v → ¬ InSlater T (Nat.zero_lt_succ 17) v) ∧
      (∀ v : Fin 18, InBanks T v → ¬ InCopeland T v) ∧
      (∀ v : Fin 18, InSlater T (Nat.zero_lt_succ 17) v → ¬ InCopeland T v) := by
  refine ⟨T18,
    ⟨⟨2, by decide⟩, banks_has_two⟩,
    ⟨⟨0, by decide⟩, (slater_unique ⟨0, by decide⟩).mpr rfl⟩,
    ⟨⟨1, by decide⟩, (copeland_unique ⟨1, by decide⟩).mpr rfl⟩,
    ?_, ?_, ?_⟩
  · intro v hB hS
    have hv : v = ⟨0, by decide⟩ := (slater_unique v).mp hS
    subst hv
    exact banks_not_zero hB
  · intro v hB hC
    have hv : v = ⟨1, by decide⟩ := (copeland_unique v).mp hC
    subst hv
    exact banks_not_one hB
  · intro v hS hC
    have h0 : v = ⟨0, by decide⟩ := (slater_unique v).mp hS
    have h1 : v = ⟨1, by decide⟩ := (copeland_unique v).mp hC
    rw [h0] at h1
    exact absurd h1 (by decide)

end TripleDisjoint
