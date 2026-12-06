import TripleDisjoint.Defs

/-!
# Challenge Statement: Order-18 Tournament with Mutually Disjoint Banks, Slater, and Copeland Sets

This file states the exact theorem to be verified against `Solution.lean`.
All tournament-solution definitions live in `TripleDisjoint/Defs.lean` (68 lines, pure Lean 4).
-/

namespace TripleDisjoint

/-- Existence of a tournament of order 18 whose Banks set, Slater set, and Copeland set
    are all nonempty and mutually pairwise disjoint. -/
theorem exists_triple_disjoint_tournament_order_18 :
    ∃ T : Tournament 18,
      (∃ v : Fin 18, InBanks T v) ∧
      (∃ v : Fin 18, InSlater T (by decide) v) ∧
      (∃ v : Fin 18, InCopeland T v) ∧
      (∀ v : Fin 18, InBanks T v → ¬ InSlater T (by decide) v) ∧
      (∀ v : Fin 18, InBanks T v → ¬ InCopeland T v) ∧
      (∀ v : Fin 18, InSlater T (by decide) v → ¬ InCopeland T v) := by
  sorry

end TripleDisjoint
