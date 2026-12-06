module

public import TripleDisjoint.Defs
public import TripleDisjoint.Data
public import TripleDisjoint.SlaterDP

public section

/-!
# Modular Slater Collapse & Uniqueness of Slater Winner `{0}` for `T18`

Proves:
1. `upsets_ord0`: `upsets T18 ord0 = 37` (with `ord0.pos 0 = 0`).
2. `upsets_ge_37`: every `ord : LinearOrder 18` has `37 ≤ upsets T18 ord`.
3. `upsets_ge_38_of_top_ne_zero`: every `ord : LinearOrder 18` whose first vertex is `v ≠ 0`
   has `38 ≤ upsets T18 ord`.
4. `slater_unique`: `InSlater T18 (by decide) v ↔ v = 0`.
-/

namespace TripleDisjoint

/-! ## Part 1: Equivalence of `upsets` and `upsetsSLO` -/

def sumFin18 (f : Fin 18 → Nat) : Nat :=
  ((List.finRange 18).map f).sum

def upsetsSLO (ord : SLO 18) : Nat :=
  sumFin18 fun u =>
    sumFin18 fun v =>
      if ord.lt u v && T18.beats v u then 1 else 0

def sloOfLinearOrder (ord : LinearOrder 18) : SLO 18 where
  lt u v := decide (ord.pos u < ord.pos v)
  irrefl x := by simp
  trans x y z hxy hyz := by
    simp only [decide_eq_true_eq] at hxy hyz ⊢
    exact Nat.lt_trans hxy hyz
  total x y hne := by
    have hpos : ord.pos x ≠ ord.pos y := fun h => hne (ord.inj x y h)
    have hval : (ord.pos x).val ≠ (ord.pos y).val := fun h => hpos (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval with h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true h)

private theorem length_filter_eq_sum_ite {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map fun x => if p x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p hd <;> simp [ih, Nat.add_comm]

private theorem length_flatMap_eq_sum_map {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun x => (f x).length).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

theorem upsets_eq_upsetsSLO (ord : LinearOrder 18) :
    upsets T18 ord = upsetsSLO (sloOfLinearOrder ord) := by
  simp only [upsets, upsetsSLO, sumFin18, sloOfLinearOrder, length_flatMap_eq_sum_map]
  exact congrArg List.sum (List.map_congr_left fun u _ => length_filter_eq_sum_ite (List.finRange 18) _)

/-! ## Part 2: Basic Summation Helpers on `Fin 18` -/

private theorem sumFin18_add (f g : Fin 18 → Nat) :
    sumFin18 (fun x => f x + g x) = sumFin18 f + sumFin18 g := by
  unfold sumFin18
  generalize List.finRange 18 = l
  induction l with
  | nil => rfl
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sumFin18_congr {f g : Fin 18 → Nat} (h : ∀ x : Fin 18, f x = g x) :
    sumFin18 f = sumFin18 g := by
  simp only [sumFin18, funext h]

private theorem sumList_le_sumList {α : Type} (l : List α) {f g : α → Nat}
    (h : ∀ x : α, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h hd) ih

private theorem sumList_zero18 {α : Type} (l : List α) :
    (l.map fun _ => (0 : Nat)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ tl ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add, ih]

private theorem sumFin18_zero : sumFin18 (fun _ => 0) = 0 :=
  sumList_zero18 (List.finRange 18)

private theorem sumFin18_le_sumFin18 {f g : Fin 18 → Nat} (h : ∀ x : Fin 18, f x ≤ g x) :
    sumFin18 f ≤ sumFin18 g :=
  sumList_le_sumList (List.finRange 18) h

private theorem sumFin18_lt_of_le_and_lt {f g : Fin 18 → Nat}
    (hle : ∀ x : Fin 18, f x ≤ g x) (v : Fin 18) (hlt : f v < g v) :
    sumFin18 f + 1 ≤ sumFin18 g := by
  have hmem : v ∈ List.finRange 18 := List.mem_finRange v
  unfold sumFin18
  generalize List.finRange 18 = l at hmem ⊢
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · have htl := sumList_le_sumList tl hle
      omega
    · have hih := ih htail
      have hhd := hle hd
      omega

private theorem sumFin18_swap (f : Fin 18 → Fin 18 → Nat) :
    (sumFin18 fun u => sumFin18 fun v => f u v) =
    (sumFin18 fun v => sumFin18 fun u => f u v) := by
  unfold sumFin18
  have hgen : ∀ (l1 l2 : List (Fin 18)),
      (l1.map fun u => (l2.map fun v => f u v).sum).sum =
      (l2.map fun v => (l1.map fun u => f u v).sum).sum := by
    intro l1
    induction l1 with
    | nil =>
      intro l2
      simp only [List.map_nil, List.sum_nil]
      exact (sumList_zero18 l2).symm
    | cons h t ih =>
      intro l2
      simp only [List.map_cons, List.sum_cons, ih l2]
      induction l2 with
      | nil => rfl
      | cons a b ihb =>
        simp only [List.map_cons, List.sum_cons]
        omega
  exact hgen (List.finRange 18) (List.finRange 18)

private theorem sumFin18_ite_comm (f : Fin 18 → Fin 18 → Nat) (p : Fin 18 → Bool) :
    (sumFin18 fun u => sumFin18 fun v => f u v) =
    (sumFin18 fun u => if p u then sumFin18 fun v => f u v else 0) +
    (sumFin18 fun u => if !p u then sumFin18 fun v => f u v else 0) := by
  rw [← sumFin18_add]
  apply sumFin18_congr
  intro u
  cases p u <;> simp

private theorem T18_modular_slater :
    ∀ u v : Fin 18, blockOf u ≠ blockOf v → T18.beats u v = Q11.beats (blockOf u) (blockOf v) := by
  decide

private theorem blockOf_repOf_slater : ∀ i : Fin 11, blockOf (repOf i) = i := by
  decide

/-! ## Part 3: Modular Collapse Lemma -/

/-- Collapse module `i` to the position of pivot vertex `p` (`blockOf p = i`), preserving
    internal relative order of module `i` and external relative order of all vertices outside `i`. -/
def collapseLT (ord : SLO 18) (i : Fin 11) (p : Fin 18) (u v : Fin 18) : Bool :=
  if blockOf u = i then
    if blockOf v = i then ord.lt u v else ord.lt p v
  else
    if blockOf v = i then ord.lt u p else ord.lt u v

def collapseSLO (ord : SLO 18) (i : Fin 11) (p : Fin 18) (hp : blockOf p = i) : SLO 18 where
  lt := collapseLT ord i p
  irrefl x := by
    unfold collapseLT
    by_cases hx : blockOf x = i <;> simp [hx, ord.irrefl]
  trans x y z hxy hyz := by
    unfold collapseLT at hxy hyz ⊢
    by_cases hx : blockOf x = i <;> by_cases hy : blockOf y = i <;> by_cases hz : blockOf z = i
    · simp only [hx, hy, hz, ite_true] at hxy hyz ⊢; exact ord.trans x y z hxy hyz
    · simp only [hx, hy, hz, ite_true, ite_false] at hxy hyz ⊢; exact hyz
    · simp only [hx, hy, hz, ite_true, ite_false] at hxy hyz ⊢
      have := ord.trans p y p hxy hyz
      rw [ord.irrefl] at this; exact absurd this (by decide)
    · simp only [hx, hy, hz, ite_true, ite_false] at hxy hyz ⊢; exact ord.trans p y z hxy hyz
    · simp only [hx, hy, hz, ite_true, ite_false] at hxy hyz ⊢; exact hxy
    · simp only [hx, hy, hz, ite_true, ite_false] at hxy hyz ⊢; exact ord.trans x p z hxy hyz
    · simp only [hx, hy, hz, ite_true, ite_false] at hxy hyz ⊢; exact ord.trans x y p hxy hyz
    · simp only [hx, hy, hz, ite_false] at hxy hyz ⊢; exact ord.trans x y z hxy hyz
  total x y hne := by
    unfold collapseLT
    by_cases hx : blockOf x = i <;> by_cases hy : blockOf y = i
    · simp only [hx, hy, ite_true]; exact ord.total x y hne
    · simp only [hx, hy, ite_true, ite_false]
      have hpy : p ≠ y := fun h => hy (h ▸ hp)
      exact ord.total p y hpy
    · simp only [hx, hy, ite_true, ite_false]
      have hxp : x ≠ p := fun h => hx (h.symm ▸ hp)
      exact ord.total x p hxp
    · simp only [hx, hy, ite_false]; exact ord.total x y hne

/-- External upset cost of vertex `u` against all vertices outside module `i`. -/
def extCost (ord : SLO 18) (i : Fin 11) (u : Fin 18) : Nat :=
  sumFin18 fun v =>
    if blockOf v ≠ i then
      (if ord.lt u v && T18.beats v u then 1 else 0) +
      (if ord.lt v u && T18.beats u v then 1 else 0)
    else 0

/-- Decomposition of `upsetsSLO ord` into (pairs inside/outside `i`) + (external upsets of `i`). -/
private theorem upsetsSLO_split_module (ord : SLO 18) (i : Fin 11) :
    upsetsSLO ord =
      (sumFin18 fun u => sumFin18 fun v =>
        if (blockOf u = i ∧ blockOf v = i) ∨ (blockOf u ≠ i ∧ blockOf v ≠ i) then
          if ord.lt u v && T18.beats v u then 1 else 0
        else 0) +
      (sumFin18 fun u => if blockOf u = i then extCost ord i u else 0) := by
  -- Split upsetsSLO into 4 quadrants: (in,in), (out,out), (in,out), (out,in)
  have hq : upsetsSLO ord =
      (sumFin18 fun u => sumFin18 fun v =>
        if (blockOf u = i ∧ blockOf v = i) ∨ (blockOf u ≠ i ∧ blockOf v ≠ i) then
          if ord.lt u v && T18.beats v u then 1 else 0
        else 0) +
      (sumFin18 fun u => sumFin18 fun v =>
        if blockOf u = i ∧ blockOf v ≠ i then
          if ord.lt u v && T18.beats v u then 1 else 0
        else 0) +
      (sumFin18 fun u => sumFin18 fun v =>
        if blockOf u ≠ i ∧ blockOf v = i then
          if ord.lt u v && T18.beats v u then 1 else 0
        else 0) := by
    unfold upsetsSLO
    rw [← sumFin18_add, ← sumFin18_add]
    apply sumFin18_congr; intro u
    rw [← sumFin18_add, ← sumFin18_add]
    apply sumFin18_congr; intro v
    by_cases hu : blockOf u = i <;> by_cases hv : blockOf v = i <;> simp [hu, hv]
  have hswap :
      (sumFin18 fun u => sumFin18 fun v =>
        if blockOf u = i ∧ blockOf v ≠ i then if ord.lt u v && T18.beats v u then 1 else 0 else 0) +
      (sumFin18 fun u => sumFin18 fun v =>
        if blockOf u ≠ i ∧ blockOf v = i then if ord.lt u v && T18.beats v u then 1 else 0 else 0) =
      (sumFin18 fun u => if blockOf u = i then extCost ord i u else 0) := by
    rw [sumFin18_swap (fun u v => if blockOf u ≠ i ∧ blockOf v = i then if ord.lt u v && T18.beats v u then 1 else 0 else 0)]
    rw [← sumFin18_add]
    apply sumFin18_congr; intro u
    by_cases hu : blockOf u = i
    · simp only [hu, ite_true, extCost]
      rw [← sumFin18_add]
      apply sumFin18_congr; intro v
      by_cases hv : blockOf v = i <;> simp [hv]
    · simp only [hu, ite_false, false_and, and_false, sumFin18_zero]
  rw [hq, Nat.add_assoc, hswap]

/-- External cost of every `u ∈ M_i` in `collapseSLO ord i p` equals `extCost ord i p`. -/
private theorem extCost_collapseSLO (ord : SLO 18) (i : Fin 11) (p : Fin 18) (hp : blockOf p = i)
    (u : Fin 18) (hu : blockOf u = i) :
    extCost (collapseSLO ord i p hp) i u = extCost ord i p := by
  unfold extCost
  apply sumFin18_congr; intro v
  by_cases hv : blockOf v = i
  · simp [hv]
  · simp only [hv, ne_eq, not_false_eq_true, ite_true]
    have hlt1 : (collapseSLO ord i p hp).lt u v = ord.lt p v := by
      simp [collapseSLO, collapseLT, hu, hv]
    have hlt2 : (collapseSLO ord i p hp).lt v u = ord.lt v p := by
      simp [collapseSLO, collapseLT, hu, hv]
    have hb1 : T18.beats v u = T18.beats v p := by
      rw [T18_modular_slater v u (by rw [hu]; exact hv),
          T18_modular_slater v p (by rw [hp]; exact hv), hu, hp]
    have hb2 : T18.beats u v = T18.beats p v := by
      rw [T18_modular_slater u v (by rw [hu]; exact Ne.symm hv),
          T18_modular_slater p v (by rw [hp]; exact Ne.symm hv), hu, hp]
    rw [hlt1, hlt2, hb1, hb2]

private theorem collapseSLO_same_part (ord : SLO 18) (i : Fin 11) (p : Fin 18) (hp : blockOf p = i) :
    (sumFin18 fun u => sumFin18 fun v =>
      if (blockOf u = i ∧ blockOf v = i) ∨ (blockOf u ≠ i ∧ blockOf v ≠ i) then
        if (collapseSLO ord i p hp).lt u v && T18.beats v u then 1 else 0
      else 0) =
    (sumFin18 fun u => sumFin18 fun v =>
      if (blockOf u = i ∧ blockOf v = i) ∨ (blockOf u ≠ i ∧ blockOf v ≠ i) then
        if ord.lt u v && T18.beats v u then 1 else 0
      else 0) := by
  apply sumFin18_congr; intro u
  apply sumFin18_congr; intro v
  by_cases hu : blockOf u = i <;> by_cases hv : blockOf v = i <;>
    simp [collapseSLO, collapseLT, hu, hv]

theorem collapseSLO_le (ord : SLO 18) (i : Fin 11) (p : Fin 18) (hp : blockOf p = i)
    (hmin : ∀ u : Fin 18, blockOf u = i → extCost ord i p ≤ extCost ord i u) :
    upsetsSLO (collapseSLO ord i p hp) ≤ upsetsSLO ord := by
  rw [upsetsSLO_split_module (collapseSLO ord i p hp) i,
      upsetsSLO_split_module ord i,
      collapseSLO_same_part ord i p hp]
  apply Nat.add_le_add_left
  apply sumFin18_le_sumFin18
  intro u
  by_cases hu : blockOf u = i
  · simp only [hu, ite_true, extCost_collapseSLO ord i p hp u hu]
    exact hmin u hu
  · simp [hu]

theorem collapseSLO_lt (ord : SLO 18) (i : Fin 11) (p : Fin 18) (hp : blockOf p = i)
    (hmin : ∀ u : Fin 18, blockOf u = i → extCost ord i p ≤ extCost ord i u)
    (v : Fin 18) (hv : blockOf v = i) (hlt : extCost ord i p < extCost ord i v) :
    upsetsSLO (collapseSLO ord i p hp) + 1 ≤ upsetsSLO ord := by
  rw [upsetsSLO_split_module (collapseSLO ord i p hp) i,
      upsetsSLO_split_module ord i,
      collapseSLO_same_part ord i p hp, Nat.add_assoc]
  apply Nat.add_le_add_left
  apply sumFin18_lt_of_le_and_lt _ v
  · simp only [hv, ite_true, extCost_collapseSLO ord i p hp v hv]
    exact hlt
  · intro u
    by_cases hu : blockOf u = i
    · simp only [hu, ite_true, extCost_collapseSLO ord i p hp u hu]
      exact hmin u hu
    · simp [hu]

/-! ## Part 4: Contiguity, Front-Block Preservation, and Iterative Collapse -/

def IsContiguous (ord : SLO 18) (j : Fin 11) : Prop :=
  ∀ a b y : Fin 18, blockOf a = j → blockOf b = j → blockOf y ≠ j →
    ord.lt a y = ord.lt b y ∧ ord.lt y a = ord.lt y b

def IsFrontBlock (ord : SLO 18) (k : Fin 11) : Prop :=
  ∀ a y : Fin 18, blockOf a = k → blockOf y ≠ k → ord.lt a y = true

private theorem collapseSLO_contiguous_self (ord : SLO 18) (i : Fin 11) (p : Fin 18) (hp : blockOf p = i) :
    IsContiguous (collapseSLO ord i p hp) i := by
  intro a b y ha hb hy
  simp [collapseSLO, collapseLT, ha, hb, hy]

private theorem collapseSLO_preserves_contiguous (ord : SLO 18) (i : Fin 11) (p : Fin 18) (hp : blockOf p = i)
    (j : Fin 11) (hji : j ≠ i) (hc : IsContiguous ord j) :
    IsContiguous (collapseSLO ord i p hp) j := by
  intro a b y ha hb hy
  have hai : blockOf a ≠ i := by rw [ha]; exact hji
  have hbi : blockOf b ≠ i := by rw [hb]; exact hji
  by_cases hyi : blockOf y = i
  · simp only [collapseSLO, collapseLT, hai, hbi, hyi, ite_false, ite_true]
    have hpj : blockOf p ≠ j := by rw [hp]; exact Ne.symm hji
    exact hc a b p ha hb hpj
  · simp only [collapseSLO, collapseLT, hai, hbi, hyi, ite_false]
    exact hc a b y ha hb hy

private theorem collapseSLO_preserves_front (ord : SLO 18) (i : Fin 11) (p : Fin 18) (hp : blockOf p = i)
    (k : Fin 11) (hki : k ≠ i) (hf : IsFrontBlock ord k) :
    IsFrontBlock (collapseSLO ord i p hp) k := by
  intro a y ha hy
  have hai : blockOf a ≠ i := by rw [ha]; exact hki
  by_cases hyi : blockOf y = i
  · simp only [collapseSLO, collapseLT, hai, hyi, ite_false, ite_true]
    exact hf a p ha (by rw [hp]; exact Ne.symm hki)
  · simp only [collapseSLO, collapseLT, hai, hyi, ite_false]
    exact hf a y ha hy

private theorem exists_min_in_module (ord : SLO 18) (i : Fin 11) :
    ∃ p : Fin 18, blockOf p = i ∧ ∀ u : Fin 18, blockOf u = i → extCost ord i p ≤ extCost ord i u := by
  let members := (List.finRange 18).filter (fun u => decide (blockOf u = i))
  have hne : members ≠ [] := by
    intro h
    have hmem : repOf i ∈ members := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (blockOf_repOf_slater i)⟩
    rw [h] at hmem; cases hmem
  have hmin_list : ∀ (l : List (Fin 18)), l ≠ [] →
      ∃ p : Fin 18, p ∈ l ∧ ∀ u : Fin 18, u ∈ l → extCost ord i p ≤ extCost ord i u := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons hd tl ih =>
      intro _
      cases tl with
      | nil =>
        refine ⟨hd, List.mem_cons_self, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact Nat.le_refl _
        · cases hmem
      | cons hd2 tl2 =>
        obtain ⟨m, hm_mem, hm_le⟩ := ih (by simp)
        by_cases hle : extCost ord i hd ≤ extCost ord i m
        · refine ⟨hd, List.mem_cons_self, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | htail
          · exact Nat.le_refl _
          · exact Nat.le_trans hle (hm_le u htail)
        · refine ⟨m, List.mem_cons_of_mem hd hm_mem, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | htail
          · omega
          · exact hm_le u htail
  obtain ⟨p, hp_mem, hp_le⟩ := hmin_list members hne
  have hp_blk : blockOf p = i := of_decide_eq_true (List.mem_filter.mp hp_mem).2
  refine ⟨p, hp_blk, fun u hu => hp_le u (List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true hu⟩)⟩

private theorem collapse_list (ls : List (Fin 11)) :
    ∀ (ord : SLO 18),
      ∃ ord' : SLO 18,
        upsetsSLO ord' ≤ upsetsSLO ord ∧
        (∀ j : Fin 11, IsContiguous ord j → IsContiguous ord' j) ∧
        (∀ i : Fin 11, i ∈ ls → IsContiguous ord' i) ∧
        (∀ k : Fin 11, k ∉ ls → IsFrontBlock ord k → IsFrontBlock ord' k) := by
  induction ls with
  | nil =>
    intro ord
    exact ⟨ord, Nat.le_refl _, fun _ h => h, fun _ h => absurd h (by simp), fun _ _ h => h⟩
  | cons i rest ih =>
    intro ord
    obtain ⟨p, hp, hmin⟩ := exists_min_in_module ord i
    let ord1 := collapseSLO ord i p hp
    have hle1 : upsetsSLO ord1 ≤ upsetsSLO ord := collapseSLO_le ord i p hp hmin
    obtain ⟨ord', hle2, hpres, hmem, hfront⟩ := ih ord1
    refine ⟨ord', Nat.le_trans hle2 hle1, ?_, ?_, ?_⟩
    · intro j hj
      apply hpres j
      by_cases hji : j = i
      · subst hji; exact collapseSLO_contiguous_self ord j p hp
      · exact collapseSLO_preserves_contiguous ord i p hp j hji hj
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact hpres x (collapseSLO_contiguous_self ord x p hp)
      · exact hmem x htail
    · intro k hk hfk
      have hki : k ≠ i := fun h => hk (h ▸ List.mem_cons_self)
      have hkrest : k ∉ rest := fun h => hk (List.mem_cons_of_mem i h)
      exact hfront k hkrest (collapseSLO_preserves_front ord i p hp k hki hfk)

/-! ## Part 5: Decomposition of Fully Contiguous `SLO 18` into Quotient + Internal 3-Cycles -/

def quotientSLO (ord : SLO 18) : SLO 11 where
  lt i j := ord.lt (repOf i) (repOf j)
  irrefl i := ord.irrefl (repOf i)
  trans i j k := ord.trans (repOf i) (repOf j) (repOf k)
  total i j hne := by
    have hrep : repOf i ≠ repOf j := fun h => hne (by rw [← blockOf_repOf_slater i, ← blockOf_repOf_slater j, h])
    exact ord.total (repOf i) (repOf j) hrep

private theorem contiguous_lt_eq_quotient (ord : SLO 18)
    (hall : ∀ j : Fin 11, IsContiguous ord j)
    (u v : Fin 18) (hne : blockOf u ≠ blockOf v) :
    ord.lt u v = (quotientSLO ord).lt (blockOf u) (blockOf v) := by
  have h1 := (hall (blockOf u) u (repOf (blockOf u)) v rfl (blockOf_repOf_slater _) (Ne.symm hne)).1
  have h2 := (hall (blockOf v) v (repOf (blockOf v)) (repOf (blockOf u)) rfl (blockOf_repOf_slater _)
    (by rw [blockOf_repOf_slater]; exact hne)).2
  exact h1.trans h2

private theorem finRange18_eq :
    List.finRange 18 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
       ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩,
       ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩,
       ⟨16, by decide⟩, ⟨17, by decide⟩] := by decide

private theorem sumFin18_single (a : Fin 18) (val : Nat) :
    sumFin18 (fun x => if x = a then val else 0) = val := by
  rcases a with ⟨aval, ahlt⟩
  simp only [sumFin18, finRange18_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  match aval, ahlt with
  | 0, _  | 1, _  | 2, _  | 3, _  | 4, _  | 5, _
  | 6, _  | 7, _  | 8, _  | 9, _  | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => simp
  | n + 18, h => omega

private theorem block_sum_arith (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Nat) :
    x0 + (x1 + (x2 + (x3 + (x4 + (x4 + (x5 + (x5 + (x6 + (x7 + (x7 + (x7 + (x7 +
      (x8 + (x8 + (x8 + (x9 + (x10 + 0))))))))))))))))) =
    1 * x0 + (1 * x1 + (1 * x2 + (1 * x3 + (2 * x4 + (2 * x5 + (1 * x6 + (4 * x7 +
      (3 * x8 + (1 * x9 + (1 * x10 + 0)))))))))) := by omega

private theorem sumFin18_group_by_block (g : Fin 11 → Nat) :
    sumFin18 (fun u => g (blockOf u)) = sumFin11 (fun i => w11 i * g i) := by
  have h11 : List.finRange 11 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
       ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
  simp only [sumFin18, sumFin11, finRange18_eq, h11, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  have hb0  : blockOf ⟨0, by decide⟩  = ⟨0, by decide⟩  := rfl
  have hb1  : blockOf ⟨1, by decide⟩  = ⟨1, by decide⟩  := rfl
  have hb2  : blockOf ⟨2, by decide⟩  = ⟨2, by decide⟩  := rfl
  have hb3  : blockOf ⟨3, by decide⟩  = ⟨3, by decide⟩  := rfl
  have hb4  : blockOf ⟨4, by decide⟩  = ⟨4, by decide⟩  := rfl
  have hb5  : blockOf ⟨5, by decide⟩  = ⟨4, by decide⟩  := rfl
  have hb6  : blockOf ⟨6, by decide⟩  = ⟨5, by decide⟩  := rfl
  have hb7  : blockOf ⟨7, by decide⟩  = ⟨5, by decide⟩  := rfl
  have hb8  : blockOf ⟨8, by decide⟩  = ⟨6, by decide⟩  := rfl
  have hb9  : blockOf ⟨9, by decide⟩  = ⟨7, by decide⟩  := rfl
  have hb10 : blockOf ⟨10, by decide⟩ = ⟨7, by decide⟩  := rfl
  have hb11 : blockOf ⟨11, by decide⟩ = ⟨7, by decide⟩  := rfl
  have hb12 : blockOf ⟨12, by decide⟩ = ⟨7, by decide⟩  := rfl
  have hb13 : blockOf ⟨13, by decide⟩ = ⟨8, by decide⟩  := rfl
  have hb14 : blockOf ⟨14, by decide⟩ = ⟨8, by decide⟩  := rfl
  have hb15 : blockOf ⟨15, by decide⟩ = ⟨8, by decide⟩  := rfl
  have hb16 : blockOf ⟨16, by decide⟩ = ⟨9, by decide⟩  := rfl
  have hb17 : blockOf ⟨17, by decide⟩ = ⟨10, by decide⟩ := rfl
  have hw0  : w11 ⟨0, by decide⟩  = 1 := rfl
  have hw1  : w11 ⟨1, by decide⟩  = 1 := rfl
  have hw2  : w11 ⟨2, by decide⟩  = 1 := rfl
  have hw3  : w11 ⟨3, by decide⟩  = 1 := rfl
  have hw4  : w11 ⟨4, by decide⟩  = 2 := rfl
  have hw5  : w11 ⟨5, by decide⟩  = 2 := rfl
  have hw6  : w11 ⟨6, by decide⟩  = 1 := rfl
  have hw7  : w11 ⟨7, by decide⟩  = 4 := rfl
  have hw8  : w11 ⟨8, by decide⟩  = 3 := rfl
  have hw9  : w11 ⟨9, by decide⟩  = 1 := rfl
  have hw10 : w11 ⟨10, by decide⟩ = 1 := rfl
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17,
      hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10]
  exact block_sum_arith (g ⟨0, by decide⟩) (g ⟨1, by decide⟩) (g ⟨2, by decide⟩) (g ⟨3, by decide⟩)
    (g ⟨4, by decide⟩) (g ⟨5, by decide⟩) (g ⟨6, by decide⟩) (g ⟨7, by decide⟩)
    (g ⟨8, by decide⟩) (g ⟨9, by decide⟩) (g ⟨10, by decide⟩)

/-- Every 3-cycle `a → b → c → a` incurs at least 1 upset under any `SLO 18`. -/
private theorem three_cycle_upset (ord : SLO 18) (a b c : Fin 18)
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (_hca_ne : c ≠ a)
    (hab : T18.beats a b = true) (hbc : T18.beats b c = true) (hca : T18.beats c a = true) :
    1 ≤ (if ord.lt b a && T18.beats a b then 1 else 0) +
        (if ord.lt c b && T18.beats b c then 1 else 0) +
        (if ord.lt a c && T18.beats c a then 1 else 0) := by
  rw [hab, hbc, hca]
  simp only [Bool.and_true]
  cases hba : ord.lt b a with
  | true => simp; omega
  | false =>
    have hab_lt : ord.lt a b = true := (ord.total a b hab_ne).resolve_right (by rw [hba]; decide)
    cases hcb : ord.lt c b with
    | true => simp
    | false =>
      have hbc_lt : ord.lt b c = true := (ord.total b c hbc_ne).resolve_right (by rw [hcb]; decide)
      have hac_lt : ord.lt a c = true := ord.trans a b c hab_lt hbc_lt
      simp [hac_lt]

private theorem intra_upsets_ge_2 (ord : SLO 18) :
    2 ≤ sumFin18 fun u => sumFin18 fun v =>
      if blockOf u = blockOf v then
        if ord.lt u v && T18.beats v u then 1 else 0
      else 0 := by
  -- Extract the two disjoint 3-cycles in block 7 (9,10,12) and block 8 (13,14,15)
  have hc7 : 1 ≤
      (if ord.lt cyc7b cyc7a && T18.beats cyc7a cyc7b then 1 else 0) +
      (if ord.lt cyc7c cyc7b && T18.beats cyc7b cyc7c then 1 else 0) +
      (if ord.lt cyc7a cyc7c && T18.beats cyc7c cyc7a then 1 else 0) :=
    three_cycle_upset ord cyc7a cyc7b cyc7c (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc8 : 1 ≤
      (if ord.lt cyc8b cyc8a && T18.beats cyc8a cyc8b then 1 else 0) +
      (if ord.lt cyc8c cyc8b && T18.beats cyc8b cyc8c then 1 else 0) +
      (if ord.lt cyc8a cyc8c && T18.beats cyc8c cyc8a then 1 else 0) :=
    three_cycle_upset ord cyc8a cyc8b cyc8c (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Sum of 6 distinct intra-block cycle pairs via `sumFin18_single`
  let edgeVal : Fin 18 → Fin 18 → Nat := fun u v =>
    if ord.lt u v && T18.beats v u then 1 else 0
  let pairInd : Fin 18 → Fin 18 → Fin 18 → Fin 18 → Nat := fun a b u v =>
    if u = a then (if v = b then edgeVal a b else 0) else 0
  have hpair_sum : ∀ a b : Fin 18,
      (sumFin18 fun u => sumFin18 fun v => pairInd a b u v) = edgeVal a b := by
    intro a b
    have hinner : ∀ u : Fin 18, (sumFin18 fun v => pairInd a b u v) = if u = a then edgeVal a b else 0 := by
      intro u
      by_cases hua : u = a
      · simp only [pairInd, hua, ite_true]; exact sumFin18_single b (edgeVal a b)
      · simp only [pairInd, hua, ite_false]; exact sumFin18_zero
    rw [sumFin18_congr hinner, sumFin18_single]
  let g : Fin 18 → Fin 18 → Nat := fun u v =>
    pairInd cyc7b cyc7a u v + pairInd cyc7c cyc7b u v + pairInd cyc7a cyc7c u v +
    pairInd cyc8b cyc8a u v + pairInd cyc8c cyc8b u v + pairInd cyc8a cyc8c u v
  have hsum_g : (sumFin18 fun u => sumFin18 fun v => g u v) =
      edgeVal cyc7b cyc7a + edgeVal cyc7c cyc7b + edgeVal cyc7a cyc7c +
      edgeVal cyc8b cyc8a + edgeVal cyc8c cyc8b + edgeVal cyc8a cyc8c := by
    simp only [g]
    have hadd2 : ∀ (f1 f2 : Fin 18 → Fin 18 → Nat),
        (sumFin18 fun u => sumFin18 fun v => f1 u v + f2 u v) =
        (sumFin18 fun u => sumFin18 fun v => f1 u v) + (sumFin18 fun u => sumFin18 fun v => f2 u v) := by
      intro f1 f2
      rw [← sumFin18_add]
      apply sumFin18_congr; intro u; exact sumFin18_add (f1 u) (f2 u)
    rw [hadd2, hadd2, hadd2, hadd2, hadd2,
        hpair_sum, hpair_sum, hpair_sum, hpair_sum, hpair_sum, hpair_sum]
  have hle : (sumFin18 fun u => sumFin18 fun v => g u v) ≤
      (sumFin18 fun u => sumFin18 fun v =>
        if blockOf u = blockOf v then edgeVal u v else 0) := by
    apply sumFin18_le_sumFin18; intro u
    apply sumFin18_le_sumFin18; intro v
    -- At most one of the 6 indicators is nonzero (all 6 vertices are pairwise distinct)
    have hdisj :
        ((u = cyc7b ∧ v = cyc7a) → blockOf u = blockOf v) ∧
        ((u = cyc7c ∧ v = cyc7b) → blockOf u = blockOf v) ∧
        ((u = cyc7a ∧ v = cyc7c) → blockOf u = blockOf v) ∧
        ((u = cyc8b ∧ v = cyc8a) → blockOf u = blockOf v) ∧
        ((u = cyc8c ∧ v = cyc8b) → blockOf u = blockOf v) ∧
        ((u = cyc8a ∧ v = cyc8c) → blockOf u = blockOf v) := by
      revert u v; decide
    have hrow : ∀ (u v : Fin 18),
        (if u = cyc7b ∧ v = cyc7a then 1 else 0) +
        (if u = cyc7c ∧ v = cyc7b then 1 else 0) +
        (if u = cyc7a ∧ v = cyc7c then 1 else 0) +
        (if u = cyc8b ∧ v = cyc8a then 1 else 0) +
        (if u = cyc8c ∧ v = cyc8b then 1 else 0) +
        (if u = cyc8a ∧ v = cyc8c then 1 else 0) ≤
        if blockOf u = blockOf v then 1 else 0 := by
      decide
    have hrew : ∀ (a b : Fin 18),
        pairInd a b u v = (if u = a ∧ v = b then 1 else 0) * edgeVal u v := by
      intro a b
      by_cases ha : u = a <;> by_cases hb : v = b <;> simp [pairInd, ha, hb]
    simp only [g, hrew]
    have hfac : ∀ c1 c2 c3 c4 c5 c6 x : Nat,
        c1 * x + c2 * x + c3 * x + c4 * x + c5 * x + c6 * x = (c1 + c2 + c3 + c4 + c5 + c6) * x := by
      intro c1 c2 c3 c4 c5 c6 x; simp [Nat.add_mul]
    rw [hfac]
    have hmul := Nat.mul_le_mul_right (edgeVal u v) (hrow u v)
    by_cases hblk : blockOf u = blockOf v
    · simp only [hblk, ite_true, Nat.one_mul] at hmul ⊢; exact hmul
    · simp only [hblk, ite_false, Nat.zero_mul] at hmul ⊢; exact hmul
  dsimp only [edgeVal] at hsum_g hle
  omega

private theorem inter_upsets_eq_weighted (ord : SLO 18) (hall : ∀ j : Fin 11, IsContiguous ord j) :
    (sumFin18 fun u => sumFin18 fun v =>
      if blockOf u ≠ blockOf v then
        if ord.lt u v && T18.beats v u then 1 else 0
      else 0) = weightedUpsets (quotientSLO ord) := by
  have hinner : ∀ u : Fin 18,
      (sumFin18 fun v =>
        if blockOf u ≠ blockOf v then
          if ord.lt u v && T18.beats v u then 1 else 0
        else 0) =
      sumFin11 fun j =>
        if (quotientSLO ord).lt (blockOf u) j && Q11.beats j (blockOf u) then w11 j else 0 := by
    intro u
    have h1 : ∀ v : Fin 18,
        (if blockOf u ≠ blockOf v then
          if ord.lt u v && T18.beats v u then 1 else 0
        else 0) =
        (if (quotientSLO ord).lt (blockOf u) (blockOf v) && Q11.beats (blockOf v) (blockOf u) then 1 else 0) := by
      intro v
      by_cases hne : blockOf u = blockOf v
      · simp [hne, (quotientSLO ord).irrefl]
      · simp only [hne, ne_eq, not_false_eq_true, ite_true]
        rw [contiguous_lt_eq_quotient ord hall u v hne,
            T18_modular_slater v u (Ne.symm hne)]
    rw [sumFin18_congr h1]
    rw [sumFin18_group_by_block (fun j => if (quotientSLO ord).lt (blockOf u) j && Q11.beats j (blockOf u) then 1 else 0)]
    unfold sumFin11
    congr 1
    apply List.map_congr_left
    intro j _
    cases ((quotientSLO ord).lt (blockOf u) j && Q11.beats j (blockOf u)) <;> simp
  rw [sumFin18_congr hinner]
  rw [sumFin18_group_by_block (fun i => sumFin11 fun j => if (quotientSLO ord).lt i j && Q11.beats j i then w11 j else 0)]
  unfold weightedUpsets subWeightedUpsets
  have hbit : ∀ i : Fin 11, bitIn 2047 i = true := by decide
  unfold sumFin11
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [hbit i, ite_true]
  -- Distribute `w11 i * sumFin11 ...` inside the sum
  have hmul_sum : ∀ (l : List (Fin 11)) (a : Nat) (f : Fin 11 → Nat),
      a * (l.map f).sum = (l.map fun x => a * f x).sum := by
    intro l a f
    induction l with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
  rw [hmul_sum]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [hbit j, Bool.true_and]
  cases ((quotientSLO ord).lt i j && Q11.beats j i) <;> simp

private theorem contiguous_upsets_decomp (ord : SLO 18) (hall : ∀ j : Fin 11, IsContiguous ord j) :
    weightedUpsets (quotientSLO ord) + 2 ≤ upsetsSLO ord := by
  have hsplit : upsetsSLO ord =
      (sumFin18 fun u => sumFin18 fun v =>
        if blockOf u ≠ blockOf v then if ord.lt u v && T18.beats v u then 1 else 0 else 0) +
      (sumFin18 fun u => sumFin18 fun v =>
        if blockOf u = blockOf v then if ord.lt u v && T18.beats v u then 1 else 0 else 0) := by
    unfold upsetsSLO
    rw [← sumFin18_add]
    apply sumFin18_congr; intro u
    rw [← sumFin18_add]
    apply sumFin18_congr; intro v
    by_cases h : blockOf u = blockOf v <;> simp [h]
  rw [hsplit, inter_upsets_eq_weighted ord hall]
  exact Nat.add_le_add_left (intra_upsets_ge_2 ord) _

/-! ## Part 6: Final Slater Theorems for `T18` -/

theorem upsets_ord0 : upsets T18 ord0 = 37 := by decide

theorem ord0_pos_zero : ord0.pos ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide

theorem upsets_ge_37 (ord : LinearOrder 18) : 37 ≤ upsets T18 ord := by
  rw [upsets_eq_upsetsSLO]
  obtain ⟨ord', hle, _, hall_mem, _⟩ := collapse_list (List.finRange 11) (sloOfLinearOrder ord)
  have hall : ∀ j : Fin 11, IsContiguous ord' j := fun j => hall_mem j (List.mem_finRange j)
  have hdecomp := contiguous_upsets_decomp ord' hall
  have hq := weightedUpsets_ge_35 (quotientSLO ord')
  omega

private theorem blockOf_eq_zero_iff (v : Fin 18) : blockOf v = ⟨0, by decide⟩ ↔ v = ⟨0, by decide⟩ := by
  revert v; decide

theorem upsets_ge_38_of_top_ne_zero (ord : LinearOrder 18) (v : Fin 18)
    (hv0 : ord.pos v = ⟨0, by decide⟩) (hne : v ≠ ⟨0, by decide⟩) :
    38 ≤ upsets T18 ord := by
  rw [upsets_eq_upsetsSLO]
  let slo := sloOfLinearOrder ord
  show 38 ≤ upsetsSLO slo
  let k := blockOf v
  have hk0 : k ≠ ⟨0, by decide⟩ := fun h => hne ((blockOf_eq_zero_iff v).mp h)
  obtain ⟨p, hp_blk, hp_min⟩ := exists_min_in_module slo k
  by_cases hstrict : extCost slo k p < extCost slo k v
  · -- Subcase A: collapsing M_k to p strictly drops upsets by >= 1, then remaining collapse gives >= 37!
    let slo1 := collapseSLO slo k p hp_blk
    have hdrop : upsetsSLO slo1 + 1 ≤ upsetsSLO slo :=
      collapseSLO_lt slo k p hp_blk hp_min v rfl hstrict
    obtain ⟨slo', hle', _, hall_mem, _⟩ := collapse_list (List.finRange 11) slo1
    have hall : ∀ j : Fin 11, IsContiguous slo' j := fun j => hall_mem j (List.mem_finRange j)
    have hdecomp := contiguous_upsets_decomp slo' hall
    have hq := weightedUpsets_ge_35 (quotientSLO slo')
    omega
  · -- Subcase B: v itself minimizes extCost in M_k; collapse M_k to v (front!), then collapse others!
    have hv_min : ∀ u : Fin 18, blockOf u = k → extCost slo k v ≤ extCost slo k u := by
      intro u hu
      have := hp_min u hu
      omega
    let slo1 := collapseSLO slo k v rfl
    have hle1 : upsetsSLO slo1 ≤ upsetsSLO slo := collapseSLO_le slo k v rfl hv_min
    have hcont_k : IsContiguous slo1 k := collapseSLO_contiguous_self slo k v rfl
    have hfront_k : IsFrontBlock slo1 k := by
      intro a y ha hy
      simp only [slo1, collapseSLO, collapseLT, ha, hy, ite_true, ite_false]
      -- v has pos 0 and y ≠ v (since blockOf y ≠ k = blockOf v), so ord.pos v < ord.pos y!
      have hyv : y ≠ v := fun h => hy (h ▸ rfl)
      have hpos_ne : ord.pos y ≠ ord.pos v := fun h => hyv (ord.inj y v h)
      have hval_pos : 0 < (ord.pos y).val := by
        have hv_val : (ord.pos v).val = 0 := congrArg Fin.val hv0
        have hne_val : (ord.pos y).val ≠ 0 := fun h => hpos_ne (Fin.ext (by omega))
        omega
      simp only [slo, sloOfLinearOrder, decide_eq_true_eq]
      have hv_val : (ord.pos v).val = 0 := congrArg Fin.val hv0
      show (ord.pos v).val < (ord.pos y).val
      omega
    let others := (List.finRange 11).filter (fun i => decide (i ≠ k))
    obtain ⟨slo', hle2, hpres, hmem_others, hfront_pres⟩ := collapse_list others slo1
    have hall : ∀ j : Fin 11, IsContiguous slo' j := by
      intro j
      by_cases hjk : j = k
      · rw [hjk]; exact hpres k hcont_k
      · exact hmem_others j (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hjk⟩)
    have hk_notin : k ∉ others := by
      intro hm
      have := of_decide_eq_true (List.mem_filter.mp hm).2
      exact this rfl
    have hfront' : IsFrontBlock slo' k := hfront_pres k hk_notin hfront_k
    have hq_first : ∀ j : Fin 11, j ≠ k → (quotientSLO slo').lt k j = true := by
      intro j hjk
      exact hfront' (repOf k) (repOf j) (blockOf_repOf_slater k) (by rw [blockOf_repOf_slater]; exact hjk)
    have hdecomp := contiguous_upsets_decomp slo' hall
    have hq36 := weightedUpsets_ge_36_of_first_ne_zero (quotientSLO slo') k hk0 hq_first
    omega

theorem slater_unique (v : Fin 18) : InSlater T18 (by decide) v ↔ v = ⟨0, by decide⟩ := by
  constructor
  · intro ⟨ord, hpos0, hmin⟩
    by_cases hv : v = ⟨0, by decide⟩
    · exact hv
    · have h38 := upsets_ge_38_of_top_ne_zero ord v hpos0 hv
      have hle := hmin ord0
      rw [upsets_ord0] at hle
      omega
  · intro hv
    subst hv
    exact ⟨ord0, ord0_pos_zero, fun ord' => by rw [upsets_ord0]; exact upsets_ge_37 ord'⟩

end TripleDisjoint
