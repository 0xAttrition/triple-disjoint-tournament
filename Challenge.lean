module

@[expose] public section

/-!
# Challenge Statement: Order-18 Tournament with Mutually Disjoint Banks, Slater, and Copeland Sets

Self-contained trusted surface (Lean core only, no custom imports).
All definitions follow the standard Social Choice formulations (Moulin 1986; Banks 1985;
Laffond & Laslier 1991; Laslier 1997; Brandt, Brill & Harrenstein 2016;
Brandt & Grundbacher 2025).
-/

namespace TripleDisjoint

/-- A tournament on `n` vertices (`Fin n`): an irreflexive, asymmetric, complete binary relation.
    `beats u v = true` means `u` dominates (beats) `v`. -/
structure Tournament (n : Nat) where
  beats : Fin n → Fin n → Bool
  irrefl : ∀ v : Fin n, beats v v = false
  complete_asym : ∀ u v : Fin n, u ≠ v → beats u v = !beats v u

/-- Out-degree (Copeland score) of vertex `v`: number of vertices beaten by `v`. -/
def outDegree {n : Nat} (T : Tournament n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => T.beats v u)).length

/-- The Copeland set: vertices maximizing out-degree in `T`. -/
def InCopeland {n : Nat} (T : Tournament n) (v : Fin n) : Prop :=
  ∀ u : Fin n, outDegree T u ≤ outDegree T v

/-- A subset `S : Fin n → Bool` of vertices is transitive in `T` if `beats` is transitive on `S`. -/
def IsTransitiveSubset {n : Nat} (T : Tournament n) (S : Fin n → Bool) : Prop :=
  ∀ a b c : Fin n, S a = true → S b = true → S c = true →
    T.beats a b = true → T.beats b c = true → T.beats a c = true

/-- `v` is the top (maximum) vertex of subset `S`: `v ∈ S` and `v` beats every other vertex in `S`. -/
def IsTopOf {n : Nat} (T : Tournament n) (S : Fin n → Bool) (v : Fin n) : Prop :=
  S v = true ∧ ∀ u : Fin n, S u = true → u ≠ v → T.beats v u = true

/-- `S` is an inclusion-maximal transitive subtournament of `T`. -/
def IsMaximalTransitive {n : Nat} (T : Tournament n) (S : Fin n → Bool) : Prop :=
  IsTransitiveSubset T S ∧
  ∀ S' : Fin n → Bool, IsTransitiveSubset T S' →
    (∀ x : Fin n, S x = true → S' x = true) →
    (∀ x : Fin n, S' x = true → S x = true)

/-- The Banks set: vertices that are the top element of some inclusion-maximal
    transitive subtournament of `T`. -/
def InBanks {n : Nat} (T : Tournament n) (v : Fin n) : Prop :=
  ∃ S : Fin n → Bool, IsMaximalTransitive T S ∧ IsTopOf T S v

/-- A strict linear ordering of `Fin n`, represented by an injective rank function `pos : Fin n → Fin n`
    mapping each vertex to its position `0` (first / top) through `n - 1` (last / bottom). -/
structure LinearOrder (n : Nat) where
  pos : Fin n → Fin n
  inj : ∀ u v : Fin n, pos u = pos v → u = v

/-- Number of upsets (reversals) of a linear ordering `ord` with respect to `T`:
    ordered pairs `(u, v)` where `u` precedes `v` (`ord.pos u < ord.pos v`) yet `v` beats `u`. -/
def upsets {n : Nat} (T : Tournament n) (ord : LinearOrder n) : Nat :=
  ((List.finRange n).flatMap fun u =>
    (List.finRange n).filter fun v => decide (ord.pos u < ord.pos v) && T.beats v u).length

/-- The Slater set: vertices that appear first (`ord.pos v = 0`) in some linear ordering
    minimizing the number of upsets. -/
def InSlater {n : Nat} (T : Tournament n) (hn : 0 < n) (v : Fin n) : Prop :=
  ∃ ord : LinearOrder n, ord.pos v = ⟨0, hn⟩ ∧
    ∀ ord' : LinearOrder n, upsets T ord ≤ upsets T ord'

/-- Existence of a tournament of order 18 whose Banks set, Slater set, and Copeland set
    are all nonempty and mutually pairwise disjoint. -/
theorem exists_triple_disjoint_tournament_order_18 :
    ∃ T : Tournament 18,
      (∃ v : Fin 18, InBanks T v) ∧
      (∃ v : Fin 18, InSlater T (Nat.zero_lt_succ 17) v) ∧
      (∃ v : Fin 18, InCopeland T v) ∧
      (∀ v : Fin 18, InBanks T v → ¬ InSlater T (Nat.zero_lt_succ 17) v) ∧
      (∀ v : Fin 18, InBanks T v → ¬ InCopeland T v) ∧
      (∀ v : Fin 18, InSlater T (Nat.zero_lt_succ 17) v → ¬ InCopeland T v) := by
  sorry

end TripleDisjoint
