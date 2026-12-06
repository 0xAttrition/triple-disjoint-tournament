module

public import TripleDisjoint.Defs
public import TripleDisjoint.Data

public section

/-!
# Copeland and Banks Proofs for `T18`

Proves:
1. `copeland_unique`: `InCopeland T18 v ↔ v = 1`
2. `banks_has_two`: `InBanks T18 2`
3. `banks_not_zero`: `¬ InBanks T18 0`
4. `banks_not_one`: `¬ InBanks T18 1`
-/

namespace TripleDisjoint

/-! ## Part 1: Copeland Set = {1} -/

private theorem outDegree_T18_1 : outDegree T18 ⟨1, by decide⟩ = 11 := by decide

private theorem outDegree_T18_lt_11 :
    ∀ u : Fin 18, u ≠ ⟨1, by decide⟩ → outDegree T18 u < 11 := by decide

theorem copeland_unique (v : Fin 18) : InCopeland T18 v ↔ v = ⟨1, by decide⟩ := by
  constructor
  · intro hv
    by_cases h1 : v = ⟨1, by decide⟩
    · exact h1
    · have hlt := outDegree_T18_lt_11 v h1
      have hle := hv ⟨1, by decide⟩
      rw [outDegree_T18_1] at hle
      omega
  · intro hv u
    subst hv
    rw [outDegree_T18_1]
    by_cases h1 : u = ⟨1, by decide⟩
    · subst h1; rw [outDegree_T18_1]; exact Nat.le_refl _
    · exact Nat.le_of_lt (outDegree_T18_lt_11 u h1)

/-! ## Part 2: `2 ∈ InBanks T18` (Nonemptiness of Banks Set) -/

private theorem isTransitive_subset_mono {n : Nat} (T : Tournament n)
    (A B : Fin n → Bool) (hB : IsTransitiveSubset T B)
    (hsub : ∀ x, A x = true → B x = true) : IsTransitiveSubset T A := by
  intro a b c ha hb hc hab hbc
  exact hB a b c (hsub a ha) (hsub b hb) (hsub c hc) hab hbc

private theorem isMaximalTransitive_of_no_single_ext {n : Nat} (T : Tournament n)
    (S : Fin n → Bool) (hS : IsTransitiveSubset T S)
    (hno : ∀ z : Fin n, S z = false → ¬ IsTransitiveSubset T (fun x => S x || decide (x = z))) :
    IsMaximalTransitive T S := by
  refine ⟨hS, fun S' hS' hsub x hx' => ?_⟩
  cases hSx : S x with
  | true => rfl
  | false =>
    exfalso
    apply hno x hSx
    apply isTransitive_subset_mono T (fun y => S y || decide (y = x)) S' hS'
    intro y hy
    cases hSy : S y with
    | true => exact hsub y hSy
    | false =>
      rw [hSy, Bool.false_or] at hy
      have hyx : y = x := of_decide_eq_true hy
      subst hyx
      exact hx'

private theorem banksWit2_trans : IsTransitiveSubset T18 banksWit2 := by
  intro a b c ha hb hc hab hbc
  revert a b c ha hb hc hab hbc
  decide

private theorem banksWit2_no_ext :
    ∀ z : Fin 18, banksWit2 z = false →
      ¬ IsTransitiveSubset T18 (fun x => banksWit2 x || decide (x = z)) := by
  -- Use decidable boolean witness: for every z outside banksWit2, there exists a 3-cycle/violation
  have hcheck : ∀ z : Fin 18, banksWit2 z = false →
      ∃ a b c : Fin 18,
        (banksWit2 a || decide (a = z)) = true ∧
        (banksWit2 b || decide (b = z)) = true ∧
        (banksWit2 c || decide (c = z)) = true ∧
        T18.beats a b = true ∧ T18.beats b c = true ∧ T18.beats a c = false := by
    decide
  intro z hz htrans
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hac⟩ := hcheck z hz
  have hac_true := htrans a b c ha hb hc hab hbc
  rw [hac] at hac_true
  exact Bool.false_ne_true hac_true

private theorem banksWit2_top : IsTopOf T18 banksWit2 ⟨2, by decide⟩ := by
  constructor
  · decide
  · intro u hu hne
    revert u hu hne
    decide

theorem banks_has_two : InBanks T18 ⟨2, by decide⟩ :=
  ⟨banksWit2, isMaximalTransitive_of_no_single_ext T18 banksWit2 banksWit2_trans banksWit2_no_ext, banksWit2_top⟩

/-! ## Part 3: Modular Projection — `0 ∉ InBanks T18` and `1 ∉ InBanks T18` -/

private theorem T18_modular :
    ∀ u v : Fin 18, blockOf u ≠ blockOf v → T18.beats u v = Q11.beats (blockOf u) (blockOf v) := by
  decide

private theorem blockOf_repOf : ∀ i : Fin 11, blockOf (repOf i) = i := by
  decide

private theorem T18_beats_asym {u v : Fin 18} (h : T18.beats u v = true) :
    T18.beats v u = false := by
  have hne : u ≠ v := by
    intro heq; subst heq; rw [T18.irrefl] at h; exact Bool.false_ne_true h
  have hc := T18.complete_asym u v hne
  rw [h] at hc
  cases hvu : T18.beats v u with
  | false => rfl
  | true => rw [hvu] at hc; exact absurd hc (by decide)

private theorem Q11_beats_asym {i j : Fin 11} (h : Q11.beats i j = true) :
    Q11.beats j i = false := by
  have hne : i ≠ j := by
    intro heq; subst heq; rw [Q11.irrefl] at h; exact Bool.false_ne_true h
  have hc := Q11.complete_asym i j hne
  rw [h] at hc
  cases hji : Q11.beats j i with
  | false => rfl
  | true => rw [hji] at hc; exact absurd hc (by decide)

/-- If every transitive subset `P` of `Q11` with top `k` is dominated by some vertex `z ∈ Q11`,
    then no vertex `v` in module `k` belongs to `InBanks T18`. -/
private theorem not_in_banks_of_quotient_dominated (k : Fin 11) (v : Fin 18)
    (hkv : blockOf v = k)
    (hdom : ∀ P : Fin 11 → Bool,
      IsTransitiveSubset Q11 P → IsTopOf Q11 P k →
      ∃ z : Fin 11, ∀ j : Fin 11, P j = true → Q11.beats z j = true) :
    ¬ InBanks T18 v := by
  intro ⟨S, ⟨hS_trans, hS_max⟩, ⟨hSv, hS_top⟩⟩
  let P : Fin 11 → Bool := fun i => (List.finRange 18).any (fun u => S u && decide (blockOf u = i))
  have hP_iff : ∀ i : Fin 11, P i = true ↔ ∃ u : Fin 18, S u = true ∧ blockOf u = i := by
    intro i
    simp only [P, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  -- 1. P is transitive in Q11
  have hP_trans : IsTransitiveSubset Q11 P := by
    intro a b c ha hb hc hab hbc
    obtain ⟨ua, hua, hba⟩ := (hP_iff a).mp ha
    obtain ⟨ub, hub, hbb⟩ := (hP_iff b).mp hb
    obtain ⟨uc, huc, hbc_blk⟩ := (hP_iff c).mp hc
    have hab_ne : a ≠ b := by intro h; subst h; rw [Q11.irrefl] at hab; exact Bool.false_ne_true hab
    have hbc_ne : b ≠ c := by intro h; subst h; rw [Q11.irrefl] at hbc; exact Bool.false_ne_true hbc
    have hac_ne : a ≠ c := by
      intro h; subst h
      have hba_f := Q11_beats_asym hab
      rw [hba_f] at hbc
      exact Bool.false_ne_true hbc
    have hTab : T18.beats ua ub = true := by
      rw [T18_modular ua ub (by rw [hba, hbb]; exact hab_ne), hba, hbb]; exact hab
    have hTbc : T18.beats ub uc = true := by
      rw [T18_modular ub uc (by rw [hbb, hbc_blk]; exact hbc_ne), hbb, hbc_blk]; exact hbc
    have hTac : T18.beats ua uc = true := hS_trans ua ub uc hua hub huc hTab hTbc
    rw [T18_modular ua uc (by rw [hba, hbc_blk]; exact hac_ne), hba, hbc_blk] at hTac
    exact hTac
  -- 2. k is top of P in Q11
  have hP_top : IsTopOf Q11 P k := by
    refine ⟨(hP_iff k).mpr ⟨v, hSv, hkv⟩, fun j hj hjk => ?_⟩
    obtain ⟨u, hu, hbu⟩ := (hP_iff j).mp hj
    have huv : u ≠ v := by intro h; subst h; exact hjk (hbu.symm.trans hkv)
    have hTvu : T18.beats v u = true := hS_top u hu huv
    rw [T18_modular v u (by rw [hkv, hbu]; exact hjk.symm), hkv, hbu] at hTvu
    exact hTvu
  -- 3. Apply quotient dominance to P
  have ⟨z, hz⟩ := hdom P hP_trans hP_top
  -- 4. Representative w = repOf z beats every element of S in T18!
  let w : Fin 18 := repOf z
  have hw_beats_all : ∀ u : Fin 18, S u = true → T18.beats w u = true := by
    intro u hu
    have hbu_in_P : P (blockOf u) = true := (hP_iff (blockOf u)).mpr ⟨u, hu, rfl⟩
    have hQz : Q11.beats z (blockOf u) = true := hz (blockOf u) hbu_in_P
    have hne : z ≠ blockOf u := by
      intro h; rw [h, Q11.irrefl] at hQz; exact Bool.false_ne_true hQz
    have hbw : blockOf w = z := blockOf_repOf z
    rw [T18_modular w u (by rw [hbw]; exact hne), hbw]
    exact hQz
  -- Hence w ∉ S
  have hw_not_in_S : S w = false := by
    cases hSw : S w with
    | false => rfl
    | true =>
      have := hw_beats_all w hSw
      rw [T18.irrefl] at this
      exact absurd this (by decide)
  -- And S' = S ∪ {w} is a strictly larger transitive subtournament of T18!
  let S' : Fin 18 → Bool := fun x => S x || decide (x = w)
  have hS'_trans : IsTransitiveSubset T18 S' := by
    intro a b c ha hb hc hab hbc
    by_cases haw : a = w
    · subst haw
      by_cases hcw : c = w
      · subst hcw
        have hba := T18_beats_asym hab
        rw [hba] at hbc; exact absurd hbc (by decide)
      · have hSc : S c = true := by
          simp only [S', Bool.or_eq_true, decide_eq_true_eq] at hc
          exact hc.resolve_right hcw
        exact hw_beats_all c hSc
    · have hSa : S a = true := by
        simp only [S', Bool.or_eq_true, decide_eq_true_eq] at ha
        exact ha.resolve_right haw
      by_cases hbw : b = w
      · subst hbw
        have hwa := hw_beats_all a hSa
        have haw_f := T18_beats_asym hwa
        rw [haw_f] at hab; exact absurd hab (by decide)
      · have hSb : S b = true := by
          simp only [S', Bool.or_eq_true, decide_eq_true_eq] at hb
          exact hb.resolve_right hbw
        by_cases hcw : c = w
        · subst hcw
          have hwb := hw_beats_all b hSb
          have hbw_f := T18_beats_asym hwb
          rw [hbw_f] at hbc; exact absurd hbc (by decide)
        · have hSc : S c = true := by
            simp only [S', Bool.or_eq_true, decide_eq_true_eq] at hc
            exact hc.resolve_right hcw
          exact hS_trans a b c hSa hSb hSc hab hbc
  have hsub : ∀ x, S x = true → S' x = true := by
    intro x hx; simp [S', hx]
  have hw_in_S' : S' w = true := by simp [S']
  have hw_in_S : S w = true := hS_max S' hS'_trans hsub w hw_in_S'
  rw [hw_not_in_S] at hw_in_S
  exact Bool.false_ne_true hw_in_S

/-- Exhaustively check all subsets `cur ⊆ P ⊆ cur ∪ xs` (16 branches for k=0, 32 for k=1):
    every transitive subset is dominated by some vertex `z : Fin 11`. -/
private def checkAllSubsets (cur : Fin 11 → Bool) : List (Fin 11) → Bool
  | [] =>
    let isTrans := (List.finRange 11).all fun a =>
      (List.finRange 11).all fun b =>
        (List.finRange 11).all fun c =>
          !(cur a && cur b && cur c && Q11.beats a b && Q11.beats b c) || Q11.beats a c
    !isTrans || (List.finRange 11).any fun z =>
      (List.finRange 11).all fun j => !cur j || Q11.beats z j
  | x :: xs =>
    checkAllSubsets cur xs &&
    checkAllSubsets (fun i => cur i || decide (i = x)) xs

private theorem checkAllSubsets_sound (xs : List (Fin 11)) :
    ∀ (cur P : Fin 11 → Bool),
      checkAllSubsets cur xs = true →
      (∀ i : Fin 11, cur i = true → P i = true) →
      (∀ i : Fin 11, P i = true → cur i = true ∨ i ∈ xs) →
      IsTransitiveSubset Q11 P →
      ∃ z : Fin 11, ∀ j : Fin 11, P j = true → Q11.beats z j = true := by
  induction xs with
  | nil =>
    intro cur P hchk hle hcover htrans
    have hEq : cur = P := funext fun i => by
      cases hc : cur i <;> cases hp : P i
      · rfl
      · rcases hcover i hp with h | h
        · rw [hc] at h; exact absurd h (by decide)
        · cases h
      · have := hle i hc; rw [hp] at this; exact absurd this (by decide)
      · rfl
    subst hEq
    simp only [checkAllSubsets] at hchk
    have hisTrans : ((List.finRange 11).all fun a =>
        (List.finRange 11).all fun b =>
          (List.finRange 11).all fun c =>
            !(cur a && cur b && cur c && Q11.beats a b && Q11.beats b c) || Q11.beats a c) = true := by
      simp only [List.all_eq_true, List.mem_finRange, true_implies]
      intro a b c
      cases ha : cur a <;> cases hb : cur b <;> cases hc : cur c <;>
      cases hab : Q11.beats a b <;> cases hbc : Q11.beats b c <;> try rfl
      simp [htrans a b c ha hb hc hab hbc]
    rw [hisTrans] at hchk
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_finRange, true_and] at hchk
    obtain ⟨z, hz⟩ := hchk
    refine ⟨z, fun j hj => ?_⟩
    rw [List.all_eq_true] at hz
    have hzj := hz j (List.mem_finRange j)
    rw [hj] at hzj
    simpa using hzj
  | cons x xs ih =>
    intro cur P hchk hle hcover htrans
    simp only [checkAllSubsets, Bool.and_eq_true] at hchk
    cases hPx : P x with
    | false =>
      apply ih cur P hchk.1 hle
      · intro i hi
        rcases hcover i hi with h | hmem
        · exact Or.inl h
        · rcases List.mem_cons.mp hmem with rfl | htail
          · rw [hPx] at hi; exact absurd hi (by decide)
          · exact Or.inr htail
      · exact htrans
    | true =>
      apply ih (fun i => cur i || decide (i = x)) P hchk.2
      · intro i hi
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hi
        rcases hi with h | rfl
        · exact hle i h
        · exact hPx
      · intro i hi
        rcases hcover i hi with h | hmem
        · exact Or.inl (by simp [h])
        · rcases List.mem_cons.mp hmem with rfl | htail
          · exact Or.inl (by simp)
          · exact Or.inr htail
      · exact htrans

private theorem check_k0 :
    checkAllSubsets (fun i => decide (i = ⟨0, by decide⟩))
      [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩] = true := by
  decide

private theorem check_k1 :
    checkAllSubsets (fun i => decide (i = ⟨1, by decide⟩))
      [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩] = true := by
  decide

private theorem dom_of_checkAllSubsets (k : Fin 11) (outList : List (Fin 11))
    (hout : ∀ j : Fin 11, Q11.beats k j = true → j ∈ outList)
    (hchk : checkAllSubsets (fun i => decide (i = k)) outList = true) :
    ∀ P : Fin 11 → Bool,
      IsTransitiveSubset Q11 P → IsTopOf Q11 P k →
      ∃ z : Fin 11, ∀ j : Fin 11, P j = true → Q11.beats z j = true := by
  intro P htrans ⟨hPk, htop⟩
  apply checkAllSubsets_sound outList (fun i => decide (i = k)) P hchk
  · intro i hi
    have hik : i = k := of_decide_eq_true hi
    subst hik; exact hPk
  · intro i hi
    by_cases hik : i = k
    · exact Or.inl (by simp [hik])
    · exact Or.inr (hout i (htop i hi hik))
  · exact htrans

theorem banks_not_zero : ¬ InBanks T18 ⟨0, by decide⟩ := by
  apply not_in_banks_of_quotient_dominated ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
  exact dom_of_checkAllSubsets ⟨0, by decide⟩
    [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩]
    (by decide) check_k0

theorem banks_not_one : ¬ InBanks T18 ⟨1, by decide⟩ := by
  apply not_in_banks_of_quotient_dominated ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)
  exact dom_of_checkAllSubsets ⟨1, by decide⟩
    [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩]
    (by decide) check_k1

end TripleDisjoint
