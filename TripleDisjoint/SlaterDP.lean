module

public import TripleDisjoint.Defs
public import TripleDisjoint.Data

@[expose] public section

/-!
# Verified Held-Karp DP Lower Bound for Weighted Slater on `(Q11, w11)`

Pure Lean 4 kernel verification (zero `sorry`, zero `native_decide`):
1. `weightedUpsets_ge_35`: every strict linear ordering of `Q11` has weighted upsets `≥ 35`.
2. `weightedUpsets_ge_36_of_first_ne_zero`: every strict linear ordering of `Q11` whose first
   element is `k ≠ 0` has weighted upsets `≥ 36`.
-/

namespace TripleDisjoint

/-- Strict linear order on `Fin n`, represented as a boolean relation `lt`. -/
structure SLO (n : Nat) where
  lt : Fin n → Fin n → Bool
  irrefl : ∀ x : Fin n, lt x x = false
  trans : ∀ x y z : Fin n, lt x y = true → lt y z = true → lt x z = true
  total : ∀ x y : Fin n, x ≠ y → lt x y = true ∨ lt y x = true

theorem SLO.asym {n : Nat} (ord : SLO n) {x y : Fin n} (h : ord.lt x y = true) :
    ord.lt y x = false := by
  cases hyx : ord.lt y x with
  | false => rfl
  | true =>
    have := ord.trans x y x h hyx
    rw [ord.irrefl] at this
    exact absurd this (by decide)

/-- Bit membership test: is vertex `u : Fin 11` in bitmask `mask`? -/
def bitIn (mask : Nat) (u : Fin 11) : Bool :=
  mask.testBit u.val

/-- Sum of `f` over `Fin 11`. -/
def sumFin11 (f : Fin 11 → Nat) : Nat :=
  ((List.finRange 11).map f).sum

/-- Weighted upsets of `ord` restricted to vertices in bitmask `mask`. -/
def subWeightedUpsets (ord : SLO 11) (mask : Nat) : Nat :=
  sumFin11 fun u =>
    if bitIn mask u then
      sumFin11 fun v =>
        if bitIn mask v && ord.lt u v && Q11.beats v u then w11 u * w11 v else 0
    else 0

/-- Full weighted upsets of `ord` on `Q11` (`mask = 2047`). -/
def weightedUpsets (ord : SLO 11) : Nat :=
  subWeightedUpsets ord 2047

/-- Fast bitmask-computed `lastCost`: cost added when placing `u` LAST after `prev`. -/
def lastCostFast (prev : Nat) (u : Fin 11) : Nat :=
  let m := prev &&& qRowMask u
  let s :=
    (if (m &&& 1) != 0 then 1 else 0) +
    (if (m &&& 2) != 0 then 1 else 0) +
    (if (m &&& 4) != 0 then 1 else 0) +
    (if (m &&& 8) != 0 then 1 else 0) +
    (if (m &&& 16) != 0 then 2 else 0) +
    (if (m &&& 32) != 0 then 2 else 0) +
    (if (m &&& 64) != 0 then 1 else 0) +
    (if (m &&& 128) != 0 then 4 else 0) +
    (if (m &&& 256) != 0 then 3 else 0) +
    (if (m &&& 512) != 0 then 1 else 0) +
    (if (m &&& 1024) != 0 then 1 else 0)
  w11 u * s

/-- Check the Held-Karp lower-bound inequality at a single mask `m` for all `u ∈ m`. -/
def checkDPMask (m : Nat) : Bool :=
  let dm := dpVal m
  (if (m &&& 1) != 0 then dm ≤ dpVal (m ^^^ 1) + lastCostFast (m ^^^ 1) ⟨0, by decide⟩ else true) &&
  (if (m &&& 2) != 0 then dm ≤ dpVal (m ^^^ 2) + lastCostFast (m ^^^ 2) ⟨1, by decide⟩ else true) &&
  (if (m &&& 4) != 0 then dm ≤ dpVal (m ^^^ 4) + lastCostFast (m ^^^ 4) ⟨2, by decide⟩ else true) &&
  (if (m &&& 8) != 0 then dm ≤ dpVal (m ^^^ 8) + lastCostFast (m ^^^ 8) ⟨3, by decide⟩ else true) &&
  (if (m &&& 16) != 0 then dm ≤ dpVal (m ^^^ 16) + lastCostFast (m ^^^ 16) ⟨4, by decide⟩ else true) &&
  (if (m &&& 32) != 0 then dm ≤ dpVal (m ^^^ 32) + lastCostFast (m ^^^ 32) ⟨5, by decide⟩ else true) &&
  (if (m &&& 64) != 0 then dm ≤ dpVal (m ^^^ 64) + lastCostFast (m ^^^ 64) ⟨6, by decide⟩ else true) &&
  (if (m &&& 128) != 0 then dm ≤ dpVal (m ^^^ 128) + lastCostFast (m ^^^ 128) ⟨7, by decide⟩ else true) &&
  (if (m &&& 256) != 0 then dm ≤ dpVal (m ^^^ 256) + lastCostFast (m ^^^ 256) ⟨8, by decide⟩ else true) &&
  (if (m &&& 512) != 0 then dm ≤ dpVal (m ^^^ 512) + lastCostFast (m ^^^ 512) ⟨9, by decide⟩ else true) &&
  (if (m &&& 1024) != 0 then dm ≤ dpVal (m ^^^ 1024) + lastCostFast (m ^^^ 1024) ⟨10, by decide⟩ else true)

/-- Check `checkDPMask` for `base, base+1, ..., base+cnt-1`. -/
def checkDPRange (base : Nat) : Nat → Bool
  | 0 => true
  | cnt + 1 => checkDPMask base && checkDPRange (base + 1) cnt

-- Verify all 2047 nonempty masks in 16 chunks (pure kernel `decide`, zero `native_decide`)!
private theorem dp_chunk_0  : checkDPRange 1    127 = true := by decide
private theorem dp_chunk_1  : checkDPRange 128  128 = true := by decide
private theorem dp_chunk_2  : checkDPRange 256  128 = true := by decide
private theorem dp_chunk_3  : checkDPRange 384  128 = true := by decide
private theorem dp_chunk_4  : checkDPRange 512  128 = true := by decide
private theorem dp_chunk_5  : checkDPRange 640  128 = true := by decide
private theorem dp_chunk_6  : checkDPRange 768  128 = true := by decide
private theorem dp_chunk_7  : checkDPRange 896  128 = true := by decide
private theorem dp_chunk_8  : checkDPRange 1024 128 = true := by decide
private theorem dp_chunk_9  : checkDPRange 1152 128 = true := by decide
private theorem dp_chunk_10 : checkDPRange 1280 128 = true := by decide
private theorem dp_chunk_11 : checkDPRange 1408 128 = true := by decide
private theorem dp_chunk_12 : checkDPRange 1536 128 = true := by decide
private theorem dp_chunk_13 : checkDPRange 1664 128 = true := by decide
private theorem dp_chunk_14 : checkDPRange 1792 128 = true := by decide
private theorem dp_chunk_15 : checkDPRange 1920 128 = true := by decide

private theorem checkDPRange_sound (base cnt : Nat) (h : checkDPRange base cnt = true) :
    ∀ m : Nat, base ≤ m → m < base + cnt → checkDPMask m = true := by
  induction cnt generalizing base with
  | zero => intro m h1 h2; omega
  | succ cnt ih =>
    intro m h1 h2
    simp only [checkDPRange, Bool.and_eq_true] at h
    by_cases heq : m = base
    · subst heq; exact h.1
    · exact ih (base + 1) h.2 m (by omega) (by omega)

private theorem checkDPMask_all (m : Nat) (hpos : 0 < m) (hlt : m < 2048) :
    checkDPMask m = true := by
  by_cases h0 : m < 128
  · exact checkDPRange_sound 1 127 dp_chunk_0 m (by omega) (by omega)
  by_cases h1 : m < 256
  · exact checkDPRange_sound 128 128 dp_chunk_1 m (by omega) (by omega)
  by_cases h2 : m < 384
  · exact checkDPRange_sound 256 128 dp_chunk_2 m (by omega) (by omega)
  by_cases h3 : m < 512
  · exact checkDPRange_sound 384 128 dp_chunk_3 m (by omega) (by omega)
  by_cases h4 : m < 640
  · exact checkDPRange_sound 512 128 dp_chunk_4 m (by omega) (by omega)
  by_cases h5 : m < 768
  · exact checkDPRange_sound 640 128 dp_chunk_5 m (by omega) (by omega)
  by_cases h6 : m < 896
  · exact checkDPRange_sound 768 128 dp_chunk_6 m (by omega) (by omega)
  by_cases h7 : m < 1024
  · exact checkDPRange_sound 896 128 dp_chunk_7 m (by omega) (by omega)
  by_cases h8 : m < 1152
  · exact checkDPRange_sound 1024 128 dp_chunk_8 m (by omega) (by omega)
  by_cases h9 : m < 1280
  · exact checkDPRange_sound 1152 128 dp_chunk_9 m (by omega) (by omega)
  by_cases h10 : m < 1408
  · exact checkDPRange_sound 1280 128 dp_chunk_10 m (by omega) (by omega)
  by_cases h11 : m < 1536
  · exact checkDPRange_sound 1408 128 dp_chunk_11 m (by omega) (by omega)
  by_cases h12 : m < 1664
  · exact checkDPRange_sound 1536 128 dp_chunk_12 m (by omega) (by omega)
  by_cases h13 : m < 1792
  · exact checkDPRange_sound 1664 128 dp_chunk_13 m (by omega) (by omega)
  by_cases h14 : m < 1920
  · exact checkDPRange_sound 1792 128 dp_chunk_14 m (by omega) (by omega)
  exact checkDPRange_sound 1920 128 dp_chunk_15 m (by omega) (by omega)

/-! ## Helper Bitwise & Summation Lemmas -/

private theorem and_pow2_ne_zero_eq_testBit (m k : Nat) :
    ((m &&& (2 ^ k)) != 0) = m.testBit k := by
  have h1 : (m &&& (2 ^ k)) = if m.testBit k then 2 ^ k else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    cases hm : m.testBit k with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.zero_testBit]
      by_cases hkj : k = j
      · subst hkj; simp [hm]
      · simp [hkj]
    | true =>
      simp only [ite_true, Nat.testBit_two_pow]
      by_cases hkj : k = j
      · subst hkj; simp [hm]
      · simp [hkj]
  rw [h1]
  cases m.testBit k with
  | false => rfl
  | true =>
    have hpos : 2 ^ k ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
    simp

private theorem xor_two_pow_add_eq (m k : Nat) (h : m.testBit k = true) :
    (m ^^^ (2 ^ k)) + 2 ^ k = m := by
  induction k generalizing m with
  | zero =>
    have hodd : m % 2 = 1 := by
      rw [Nat.testBit_zero] at h
      cases hmod : m % 2 with
      | zero => simp [hmod] at h
      | succ n =>
        have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
        omega
    have hxor : m ^^^ 1 = m - 1 := by
      apply Nat.eq_of_testBit_eq
      intro j
      cases j with
      | zero =>
        rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero]
        have hm1 : (m - 1) % 2 = 0 := by omega
        simp [hodd, hm1]
      | succ j =>
        rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [hdiv]
        simp
    rw [Nat.pow_zero, hxor]; omega
  | succ k ih =>
    have hbit : (m / 2).testBit k = true := by
      rwa [Nat.testBit_succ] at h
    have hih := ih (m / 2) hbit
    have hdiv : (m ^^^ 2 ^ (k + 1)) / 2 = (m / 2) ^^^ 2 ^ k := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow,
          Nat.testBit_two_pow, Nat.testBit_div_two]
      simp
    have hmod : (m ^^^ 2 ^ (k + 1)) % 2 = m % 2 := by
      have hb : (m ^^^ 2 ^ (k + 1)).testBit 0 = m.testBit 0 := by
        rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp
      simp only [Nat.testBit_zero] at hb
      have hlt1 : (m ^^^ 2 ^ (k + 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hlt2 : m % 2 < 2 := Nat.mod_lt _ (by decide)
      cases h1 : (m ^^^ 2 ^ (k + 1)) % 2 <;> cases h2 : m % 2 <;> simp_all <;> omega
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

private theorem xor_two_pow_lt (m k : Nat) (h : m.testBit k = true) :
    (m ^^^ (2 ^ k)) < m := by
  have heq := xor_two_pow_add_eq m k h
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  omega

private theorem qBeats_eq_testBit (u v : Fin 11) :
    Q11.beats u v = (qRowMask u).testBit v.val := by
  revert u v; decide

private theorem dp_step_ineq (m : Nat) (hpos : 0 < m) (hlt : m < 2048) (u : Fin 11)
    (hu : bitIn m u = true) :
    dpVal m ≤ dpVal (m ^^^ 2 ^ u.val) + lastCostFast (m ^^^ 2 ^ u.val) u := by
  have hchk := checkDPMask_all m hpos hlt
  simp only [checkDPMask, Bool.and_eq_true] at hchk
  rcases u with ⟨uval, hult⟩
  have htest : m.testBit uval = true := hu
  have hand : ∀ k : Nat, m.testBit k = true → ((m &&& (2 ^ k)) != 0) = true := by
    intro k hk; rw [and_pow2_ne_zero_eq_testBit, hk]
  match uval, hult with
  | 0, _  => have h := hchk.1.1.1.1.1.1.1.1.1.1; rw [hand 0 htest] at h; simpa using h
  | 1, _  => have h := hchk.1.1.1.1.1.1.1.1.1.2; rw [hand 1 htest] at h; simpa using h
  | 2, _  => have h := hchk.1.1.1.1.1.1.1.1.2;   rw [hand 2 htest] at h; simpa using h
  | 3, _  => have h := hchk.1.1.1.1.1.1.1.2;     rw [hand 3 htest] at h; simpa using h
  | 4, _  => have h := hchk.1.1.1.1.1.1.2;       rw [hand 4 htest] at h; simpa using h
  | 5, _  => have h := hchk.1.1.1.1.1.2;         rw [hand 5 htest] at h; simpa using h
  | 6, _  => have h := hchk.1.1.1.1.2;           rw [hand 6 htest] at h; simpa using h
  | 7, _  => have h := hchk.1.1.1.2;             rw [hand 7 htest] at h; simpa using h
  | 8, _  => have h := hchk.1.1.2;               rw [hand 8 htest] at h; simpa using h
  | 9, _  => have h := hchk.1.2;                 rw [hand 9 htest] at h; simpa using h
  | 10, _ => have h := hchk.2;                   rw [hand 10 htest] at h; simpa using h

private theorem sumList_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sumFin11_add (f g : Fin 11 → Nat) :
    sumFin11 (fun x => f x + g x) = sumFin11 f + sumFin11 g :=
  sumList_add (List.finRange 11) f g

private theorem sumFin11_congr {f g : Fin 11 → Nat} (h : ∀ x : Fin 11, f x = g x) :
    sumFin11 f = sumFin11 g := by
  simp only [sumFin11, funext h]

private theorem sumList_zero {α : Type} (l : List α) :
    (l.map (fun _ => (0 : Nat))).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ tl ih => simp [ih]

private theorem sumFin11_zero : sumFin11 (fun _ => 0) = 0 :=
  sumList_zero (List.finRange 11)

private theorem finRange11_eq :
    List.finRange 11 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
       ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩,
       ⟨10, by decide⟩] := by
  decide

private theorem sumFin11_single (u : Fin 11) (val : Nat) :
    sumFin11 (fun x => if x = u then val else 0) = val := by
  rcases u with ⟨uval, hult⟩
  simp only [sumFin11, finRange11_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  match uval, hult with
  | 0, _  | 1, _  | 2, _  | 3, _  | 4, _
  | 5, _  | 6, _  | 7, _  | 8, _  | 9, _  | 10, _ => simp

private theorem mul_ite_zero (a c : Nat) (b : Bool) :
    a * (if b = true then c else 0) = if b = true then c * a else 0 := by
  cases b <;> simp [Nat.mul_comm]

private theorem lastCostFast_eq_sum (prev : Nat) (u : Fin 11) :
    lastCostFast prev u =
      sumFin11 (fun v => if bitIn prev v && Q11.beats u v then w11 v * w11 u else 0) := by
  have hterm : ∀ v : Fin 11,
      (((prev &&& qRowMask u) &&& (2 ^ v.val)) != 0) = (bitIn prev v && Q11.beats u v) := by
    intro v
    rw [and_pow2_ne_zero_eq_testBit, Nat.testBit_and, bitIn, qBeats_eq_testBit]
  have h0  : ((prev &&& qRowMask u) &&& 1 != 0)    = (bitIn prev ⟨0, by decide⟩ && Q11.beats u ⟨0, by decide⟩) := hterm ⟨0, by decide⟩
  have h1  : ((prev &&& qRowMask u) &&& 2 != 0)    = (bitIn prev ⟨1, by decide⟩ && Q11.beats u ⟨1, by decide⟩) := hterm ⟨1, by decide⟩
  have h2  : ((prev &&& qRowMask u) &&& 4 != 0)    = (bitIn prev ⟨2, by decide⟩ && Q11.beats u ⟨2, by decide⟩) := hterm ⟨2, by decide⟩
  have h3  : ((prev &&& qRowMask u) &&& 8 != 0)    = (bitIn prev ⟨3, by decide⟩ && Q11.beats u ⟨3, by decide⟩) := hterm ⟨3, by decide⟩
  have h4  : ((prev &&& qRowMask u) &&& 16 != 0)   = (bitIn prev ⟨4, by decide⟩ && Q11.beats u ⟨4, by decide⟩) := hterm ⟨4, by decide⟩
  have h5  : ((prev &&& qRowMask u) &&& 32 != 0)   = (bitIn prev ⟨5, by decide⟩ && Q11.beats u ⟨5, by decide⟩) := hterm ⟨5, by decide⟩
  have h6  : ((prev &&& qRowMask u) &&& 64 != 0)   = (bitIn prev ⟨6, by decide⟩ && Q11.beats u ⟨6, by decide⟩) := hterm ⟨6, by decide⟩
  have h7  : ((prev &&& qRowMask u) &&& 128 != 0)  = (bitIn prev ⟨7, by decide⟩ && Q11.beats u ⟨7, by decide⟩) := hterm ⟨7, by decide⟩
  have h8  : ((prev &&& qRowMask u) &&& 256 != 0)  = (bitIn prev ⟨8, by decide⟩ && Q11.beats u ⟨8, by decide⟩) := hterm ⟨8, by decide⟩
  have h9  : ((prev &&& qRowMask u) &&& 512 != 0)  = (bitIn prev ⟨9, by decide⟩ && Q11.beats u ⟨9, by decide⟩) := hterm ⟨9, by decide⟩
  have h10 : ((prev &&& qRowMask u) &&& 1024 != 0) = (bitIn prev ⟨10, by decide⟩ && Q11.beats u ⟨10, by decide⟩) := hterm ⟨10, by decide⟩
  simp only [lastCostFast, sumFin11, finRange11_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  simp only [Nat.mul_add, mul_ite_zero]
  have hw0  : w11 ⟨0, by decide⟩ = 1 := rfl
  have hw1  : w11 ⟨1, by decide⟩ = 1 := rfl
  have hw2  : w11 ⟨2, by decide⟩ = 1 := rfl
  have hw3  : w11 ⟨3, by decide⟩ = 1 := rfl
  have hw4  : w11 ⟨4, by decide⟩ = 2 := rfl
  have hw5  : w11 ⟨5, by decide⟩ = 2 := rfl
  have hw6  : w11 ⟨6, by decide⟩ = 1 := rfl
  have hw7  : w11 ⟨7, by decide⟩ = 4 := rfl
  have hw8  : w11 ⟨8, by decide⟩ = 3 := rfl
  have hw9  : w11 ⟨9, by decide⟩ = 1 := rfl
  have hw10 : w11 ⟨10, by decide⟩ = 1 := rfl
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10]
  omega

/-! ## Strong Induction Proof of `dpVal m ≤ subWeightedUpsets ord m` -/

private theorem bitIn_xor_single (m : Nat) (u v : Fin 11) (hu : bitIn m u = true) :
    bitIn (m ^^^ 2 ^ u.val) v = (bitIn m v && decide (v ≠ u)) := by
  simp only [bitIn, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases huv : v = u
  · subst huv
    simp [bitIn] at hu
    simp [hu]
  · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h.symm)
    simp [huv, hne]

private theorem subWeightedUpsets_split_last (ord : SLO 11) (m : Nat) (u : Fin 11)
    (hu : bitIn m u = true)
    (hmax : ∀ v : Fin 11, bitIn m v = true → v ≠ u → ord.lt v u = true) :
    subWeightedUpsets ord m =
      subWeightedUpsets ord (m ^^^ 2 ^ u.val) + lastCostFast (m ^^^ 2 ^ u.val) u := by
  let prev := m ^^^ 2 ^ u.val
  rw [lastCostFast_eq_sum prev u]
  simp only [subWeightedUpsets]
  rw [← sumFin11_add]
  apply sumFin11_congr
  intro x
  by_cases hxu : x = u
  · subst hxu
    have hprev_u : bitIn (m ^^^ 2 ^ x.val) x = false := by rw [bitIn_xor_single m x x hu]; simp
    simp only [hu, ite_true, hprev_u, Bool.false_eq_true, ite_false, Q11.irrefl, Bool.and_false, Nat.add_zero]
    -- Every inner term is 0 since x is max of m under ord
    have hinner : ∀ v : Fin 11,
        (if (bitIn m v && ord.lt x v && Q11.beats v x) = true then w11 x * w11 v else 0) = 0 := by
      intro v
      cases hmv : bitIn m v with
      | false => simp
      | true =>
        by_cases hvx : v = x
        · subst hvx; simp [ord.irrefl]
        · have hlt := hmax v hmv hvx
          have hfalse := ord.asym hlt
          simp [hfalse]
    rw [sumFin11_congr hinner, sumFin11_zero]
  · have hbit_x : bitIn prev x = bitIn m x := by
      rw [bitIn_xor_single m u x hu]; simp [hxu]
    rw [hbit_x]
    cases hmx : bitIn m x with
    | false => simp
    | true =>
      simp only [ite_true, Bool.true_and]
      -- Split inner sum at v = u vs v ≠ u
      have hsplit : ∀ v : Fin 11,
          (if (bitIn m v && ord.lt x v && Q11.beats v x) = true then w11 x * w11 v else 0) =
          (if (bitIn prev v && ord.lt x v && Q11.beats v x) = true then w11 x * w11 v else 0) +
          (if v = u then (if Q11.beats u x = true then w11 x * w11 u else 0) else 0) := by
        intro v
        by_cases hvu : v = u
        · subst hvu
          have hpv : bitIn prev v = false := by rw [bitIn_xor_single m v v hu]; simp
          have hlt : ord.lt x v = true := hmax x hmx hxu
          simp [hu, hpv, hlt]
        · have hpv : bitIn prev v = bitIn m v := by rw [bitIn_xor_single m u v hu]; simp [hvu]
          simp [hpv, hvu]
      rw [sumFin11_congr hsplit, sumFin11_add, sumFin11_single]

private theorem exists_bit_of_pos_lt_2048 (m : Nat) (hpos : 0 < m) (hlt : m < 2048) :
    ∃ u : Fin 11, bitIn m u = true := by
  apply Decidable.byContradiction
  intro hnone
  have hall : ∀ k : Nat, m.testBit k = false := by
    intro k
    by_cases hk : k < 11
    · cases htb : m.testBit k with
      | false => rfl
      | true =>
        exfalso
        exact hnone ⟨⟨k, hk⟩, htb⟩
    · apply Nat.testBit_lt_two_pow
      have h2 : 2048 ≤ 2 ^ k := by
        have h11 : 11 ≤ k := by omega
        exact Nat.le_trans (by decide : 2048 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by decide) h11)
      omega
  have hm0 : m = 0 := Nat.eq_of_testBit_eq fun k => by rw [hall k, Nat.zero_testBit]
  omega

private theorem exists_max_in_list {n : Nat} (ord : SLO n) :
    ∀ (l : List (Fin n)), l ≠ [] →
      ∃ u : Fin n, u ∈ l ∧ ∀ v : Fin n, v ∈ l → v ≠ u → ord.lt v u = true := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons hd tl ih =>
    intro _
    cases tl with
    | nil =>
      refine ⟨hd, List.mem_cons_self, fun v hv hne => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hmem
      · exact absurd rfl hne
      · cases hmem
    | cons hd2 tl2 =>
      obtain ⟨m, hm_mem, hm_max⟩ := ih (by simp)
      by_cases heq : hd = m
      · subst heq
        refine ⟨hd, List.mem_cons_self, fun v hv hne => ?_⟩
        rcases List.mem_cons.mp hv with rfl | htail
        · exact absurd rfl hne
        · exact hm_max v htail hne
      · rcases ord.total hd m heq with hlt | hgt
        · refine ⟨m, List.mem_cons_of_mem hd hm_mem, fun v hv hne => ?_⟩
          rcases List.mem_cons.mp hv with rfl | htail
          · exact hlt
          · exact hm_max v htail hne
        · refine ⟨hd, List.mem_cons_self, fun v hv hne => ?_⟩
          rcases List.mem_cons.mp hv with rfl | htail
          · exact absurd rfl hne
          · by_cases hvm : v = m
            · subst hvm; exact hgt
            · exact ord.trans v m hd (hm_max v htail hvm) hgt

private theorem dpVal_0 : dpVal 0 = 0 := by decide
private theorem dpVal_2047 : dpVal 2047 = 35 := by decide

theorem dpVal_le_subWeightedUpsets (ord : SLO 11) :
    ∀ m : Nat, m < 2048 → dpVal m ≤ subWeightedUpsets ord m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hlt
    by_cases hm0 : m = 0
    · subst hm0; rw [dpVal_0]; exact Nat.zero_le _
    · have hpos : 0 < m := by omega
      obtain ⟨u0, hu0⟩ := exists_bit_of_pos_lt_2048 m hpos hlt
      let lst := (List.finRange 11).filter (bitIn m)
      have hne : lst ≠ [] := by
        intro hemp
        have hmem : u0 ∈ lst := List.mem_filter.mpr ⟨List.mem_finRange u0, hu0⟩
        rw [hemp] at hmem; cases hmem
      obtain ⟨u, hu_mem, hu_max⟩ := exists_max_in_list ord lst hne
      have hu : bitIn m u = true := (List.mem_filter.mp hu_mem).2
      have hmax : ∀ v : Fin 11, bitIn m v = true → v ≠ u → ord.lt v u = true := by
        intro v hv hvu
        exact hu_max v (List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩) hvu
      let prev := m ^^^ 2 ^ u.val
      have hprev_lt : prev < m := xor_two_pow_lt m u.val hu
      have hih : dpVal prev ≤ subWeightedUpsets ord prev := ih prev hprev_lt (by omega)
      have hstep := dp_step_ineq m hpos hlt u hu
      have hsplit := subWeightedUpsets_split_last ord m u hu hmax
      rw [hsplit]
      exact Nat.le_trans hstep (Nat.add_le_add_right hih _)

theorem weightedUpsets_ge_35 (ord : SLO 11) : 35 ≤ weightedUpsets ord := by
  rw [← dpVal_2047]
  exact dpVal_le_subWeightedUpsets ord 2047 (by decide)

/-! ## Strict Lower Bound `≥ 36` When First Element `k ≠ 0` -/

private def firstCostLB (k : Fin 11) : Nat :=
  sumFin11 (fun v => if v ≠ k && Q11.beats v k then w11 k * w11 v else 0) +
  dpVal (2047 ^^^ 2 ^ k.val)

private theorem firstCostLB_ge_36 :
    ∀ k : Fin 11, k ≠ ⟨0, by decide⟩ → 36 ≤ firstCostLB k := by
  decide

private theorem bitIn_2047 (v : Fin 11) : bitIn 2047 v = true := by
  revert v; decide

theorem weightedUpsets_ge_36_of_first_ne_zero (ord : SLO 11) (k : Fin 11)
    (hk0 : k ≠ ⟨0, by decide⟩)
    (hfirst : ∀ v : Fin 11, v ≠ k → ord.lt k v = true) :
    36 ≤ weightedUpsets ord := by
  let rest := 2047 ^^^ 2 ^ k.val
  have hrest_lt : rest < 2048 := by
    have := xor_two_pow_lt 2047 k.val (bitIn_2047 k)
    omega
  have hdp := dpVal_le_subWeightedUpsets ord rest hrest_lt
  have hsplit : weightedUpsets ord =
      sumFin11 (fun v => if v ≠ k && Q11.beats v k then w11 k * w11 v else 0) +
      subWeightedUpsets ord rest := by
    simp only [weightedUpsets, subWeightedUpsets]
    -- Separate outer index u = k vs u ≠ k
    have houter : ∀ u : Fin 11,
        (if bitIn 2047 u = true then
          sumFin11 fun v => if (bitIn 2047 v && ord.lt u v && Q11.beats v u) = true then w11 u * w11 v else 0
        else 0) =
        (if u = k then
          sumFin11 fun v => if (decide (v ≠ k) && Q11.beats v k) = true then w11 k * w11 v else 0
        else 0) +
        (if bitIn rest u = true then
          sumFin11 fun v => if (bitIn rest v && ord.lt u v && Q11.beats v u) = true then w11 u * w11 v else 0
        else 0) := by
      intro u
      by_cases huk : u = k
      · subst huk
        have hru : bitIn rest u = false := by rw [bitIn_xor_single 2047 u u (bitIn_2047 u)]; simp
        simp only [bitIn_2047, ite_true, hru, Bool.false_eq_true, ite_false, Nat.add_zero]
        apply sumFin11_congr
        intro v
        by_cases hvu : v = u
        · subst hvu; simp [ord.irrefl]
        · simp [hvu, hfirst v hvu]
      · have hru : bitIn rest u = true := by rw [bitIn_xor_single 2047 k u (bitIn_2047 k)]; simp [bitIn_2047, huk]
        simp only [bitIn_2047, ite_true, huk, ite_false, hru, Nat.zero_add]
        apply sumFin11_congr
        intro v
        by_cases hvk : v = k
        · subst hvk
          have hrv : bitIn rest v = false := by rw [bitIn_xor_single 2047 v v (bitIn_2047 v)]; simp
          have hfalse : ord.lt u v = false := ord.asym (hfirst u huk)
          simp [hrv, hfalse]
        · have hrv : bitIn rest v = true := by rw [bitIn_xor_single 2047 k v (bitIn_2047 k)]; simp [bitIn_2047, hvk]
          simp [hrv]
    rw [sumFin11_congr houter, sumFin11_add, sumFin11_single]
  rw [hsplit]
  exact Nat.le_trans (firstCostLB_ge_36 k hk0) (Nat.add_le_add_left hdp _)

end TripleDisjoint
