module
public import Init

/-!
# Fixed 170 days from a movable start with reference age 730

Coordinates are ages after 720, clipped at 0 and 194. Each slot stores the
control coordinate, the loaded coordinate and the start offset. The three plans
below are projections of the public frequency table, checked independently by
the replay program. No empirical matching of actual animals is presumed.
-/
public section
namespace Reference

structure Slot where
  x : Int
  y : Int
  s : Int

def leave (e : Slot) : Int := if e.s = 10 then 0 else 1
def days (t s : Int) := min 170 (max (t-s) 0)
def gap (e : Slot) := days e.y e.s - days e.x e.s
def joint (e : Slot) := if e.s < e.x ∧ e.s < e.y then gap e else 0
def twice (e : Slot) := 2 * joint e - gap e

def fu (x : Int) :=
  if x ≤ 10 then -302 else if x ≤ 24 then -288
  else min 0 (min (48 - min x 180) (x - 37))
def fv (y : Int) :=
  if y ≤ 0 then 27 else if y ≤ 10 then y - 34 else min y 180 - 48
def mu (x : Int) :=
  if x ≤ 24 then -134 else min 0 (min (46 - min x 180) (56 - x))
def mv (y : Int) :=
  if y ≤ 0 then 0 else if y ≤ 10 then y - 36 else min y 180 - 46

private theorem limits (t s : Int) (hs : 0 ≤ s) (hu : s ≤ 24) :
    0 ≤ days t s ∧ days t s ≤ 170 ∧
    (0 < t → min t 180 - 24 ≤ days t s) ∧
    (s = 10 → 10 < t → days t s = min t 180 - 10) ∧
    (s < t → days t s ≤ t-s) := by
  unfold days
  omega

set_option maxHeartbeats 1600000 in
theorem femalePrice (e : Slot) (hs : 0 ≤ e.s) (hu : e.s ≤ 24) :
    fu e.x + fv e.y - 14 * leave e ≤ twice e := by
  have ux := limits e.x e.s hs hu
  have uy := limits e.y e.s hs hu
  by_cases standard : e.s = 10
  · simp only [fu, fv, leave, twice, joint, gap, standard, ite_true, days]
    repeat' first | omega | split
  have low : -170 ≤ twice e := by
    unfold twice joint gap
    split <;> omega
  have hi : fv e.y ≤ 132 := by
    unfold fv
    repeat' first | omega | split
  simp only [leave, ite_eq_right standard, Int.mul_one]
  by_cases early : e.x ≤ 24
  · have a : fu e.x ≤ -288 := by unfold fu; repeat' first | omega | split
    omega
  have h1 : fu e.x ≤ 0 ∧ fu e.x ≤ 48 - min e.x 180 ∧ fu e.x ≤ e.x - 37 := by
    unfold fu
    repeat' first | omega | split
  have alive : e.s < e.x := by omega
  simp only [twice, joint, gap, alive, true_and, fv, days]
  repeat' first | omega | split

set_option maxHeartbeats 1600000 in
theorem malePrice (e : Slot) (hs : 0 ≤ e.s) (hu : e.s ≤ 24) :
    mu e.x + mv e.y - 10 * leave e ≤ joint e := by
  by_cases standard : e.s = 10
  · simp only [mu, mv, leave, joint, gap, standard, ite_true, days]
    repeat' first | omega | split
  simp only [leave, ite_eq_right standard, Int.mul_one]
  by_cases early : e.x ≤ 24
  · simp only [mu, ite_eq_left early, mv, joint, gap, days]
    repeat' first | omega | split
  have hx : mu e.x ≤ 0 ∧ mu e.x ≤ 46 - min e.x 180 ∧ mu e.x ≤ 56 - e.x := by
    unfold mu
    repeat' first | omega | split
  have alive : e.s < e.x := by omega
  simp only [joint, gap, alive, true_and, mv, days]
  repeat' first | omega | split

def valid (p : List Slot) := ∀ e ∈ p, 0 ≤ e.s ∧ e.s ≤ 24
def count (p : List Slot) := (p.map leave).sum
def amount (f : Slot → Int) (p : List Slot) := (p.map f).sum
def sum (f : Int → Int) (xs : List Int) := (xs.map f).sum

def copies {α : Type} (xs : List α) : Nat → List α
  | 0 => []
  | k+1 => xs ++ copies xs k

private theorem permutation {xs ys : List Int} (f : Int → Int) (p : xs.Perm ys) :
    sum f xs = sum f ys := by
  unfold sum
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem repeated (f : Int → Int) (xs : List Int) (k : Nat) :
    sum f (copies xs k) = (k : Int) * sum f xs := by
  induction k with
  | zero => simp [sum, copies]
  | succ k ih =>
    unfold sum at *
    rw [copies, List.map_append, List.sum_append_int, ih, Int.natCast_succ,
        Int.add_mul, Int.one_mul, Int.add_comm]

private theorem add (u v : Int → Int) (penalty : Int) (score : Slot → Int)
    (localBound : ∀ e : Slot, 0 ≤ e.s → e.s ≤ 24 →
       u e.x + v e.y - penalty * leave e ≤ score e)
    (rows : List Slot) (ok : valid rows) :
    sum u (rows.map Slot.x) + sum v (rows.map Slot.y) -
    penalty * count rows ≤ amount score rows := by
  induction rows with
  | nil => simp [sum, count, amount]
  | cons e rows ih =>
    have he := ok e (by simp)
    have step := localBound e he.1 he.2
    have rest := ih (fun f hf ↦ ok f (List.mem_cons_of_mem _ hf))
    simp only [sum, count, amount, List.map_cons, List.sum_cons, Int.mul_add] at rest ⊢
    omega

def sameMargins (k : Nat) (base p : List Slot) :=
  (p.map Slot.x).Perm (copies (base.map Slot.x) k) ∧
  (p.map Slot.y).Perm (copies (base.map Slot.y) k)

private theorem priced (u v : Int → Int) (penalty : Int) (score : Slot → Int)
    (localBound : ∀ e : Slot, 0 ≤ e.s → e.s ≤ 24 →
       u e.x + v e.y - penalty * leave e ≤ score e)
    (base p : List Slot) (k : Nat) (pm : sameMargins k base p) (ok : valid p)
    (constant : Int) (hc : sum u (base.map Slot.x) + sum v (base.map Slot.y) = constant) :
    (k:Int) * constant - penalty * count p ≤ amount score p := by
  have h := add u v penalty score localBound p ok
  rw [permutation _ pm.1, permutation _ pm.2, repeated, repeated, ← Int.mul_add, hc] at h
  exact h

def planF12 : List Slot :=
  [⟨0,194,10⟩,⟨0,194,10⟩,⟨0,194,10⟩,⟨0,194,10⟩,⟨7,194,10⟩,
   ⟨23,194,24⟩,⟨37,0,10⟩,⟨48,2,0⟩,⟨48,13,10⟩,⟨64,181,10⟩,
   ⟨72,182,10⟩,⟨79,191,10⟩,⟨86,192,10⟩,⟨91,194,10⟩,⟨91,194,10⟩,
   ⟨91,194,10⟩,⟨99,194,10⟩,⟨99,194,10⟩,⟨104,194,10⟩,⟨104,194,10⟩,
   ⟨105,194,10⟩,⟨105,194,10⟩,⟨109,194,10⟩,⟨116,194,10⟩,⟨116,194,10⟩,
   ⟨117,194,10⟩,⟨117,194,10⟩,⟨123,194,10⟩,⟨127,194,10⟩,⟨131,194,10⟩,
   ⟨132,194,10⟩,⟨135,194,10⟩,⟨143,194,10⟩,⟨145,194,10⟩,⟨153,194,10⟩,
   ⟨154,194,10⟩,⟨166,194,10⟩,⟨166,194,10⟩,⟨174,194,10⟩,⟨177,194,10⟩,
   ⟨177,194,10⟩,⟨180,194,10⟩,⟨180,194,10⟩,⟨181,194,10⟩,⟨182,194,10⟩,
   ⟨190,194,10⟩,⟨194,33,24⟩,⟨194,47,24⟩,⟨194,76,24⟩,⟨194,108,24⟩,
   ⟨194,127,24⟩,⟨194,137,24⟩,⟨194,154,24⟩,⟨194,156,24⟩,⟨194,159,24⟩,
   ⟨194,164,24⟩,⟨194,166,10⟩,⟨194,169,10⟩,⟨194,172,10⟩,⟨194,179,10⟩]

def planF13 : List Slot :=
  [⟨0,194,10⟩,⟨0,194,10⟩,⟨0,194,10⟩,⟨0,194,10⟩,⟨7,194,10⟩,
   ⟨23,194,24⟩,⟨37,0,10⟩,⟨48,2,0⟩,⟨48,13,10⟩,⟨64,181,10⟩,
   ⟨72,182,10⟩,⟨79,191,10⟩,⟨86,192,10⟩,⟨91,194,10⟩,⟨91,194,10⟩,
   ⟨91,194,10⟩,⟨99,194,10⟩,⟨99,194,10⟩,⟨104,194,10⟩,⟨104,194,10⟩,
   ⟨105,194,10⟩,⟨105,194,10⟩,⟨109,194,10⟩,⟨116,194,10⟩,⟨116,194,10⟩,
   ⟨117,194,10⟩,⟨117,194,10⟩,⟨123,194,10⟩,⟨127,194,10⟩,⟨131,194,10⟩,
   ⟨132,194,10⟩,⟨135,194,10⟩,⟨143,194,10⟩,⟨145,194,10⟩,⟨153,194,10⟩,
   ⟨154,194,10⟩,⟨166,194,10⟩,⟨166,194,10⟩,⟨174,194,10⟩,⟨177,194,10⟩,
   ⟨177,194,10⟩,⟨180,194,10⟩,⟨180,194,10⟩,⟨181,194,10⟩,⟨182,194,10⟩,
   ⟨190,194,10⟩,⟨194,33,24⟩,⟨194,47,24⟩,⟨194,76,24⟩,⟨194,108,24⟩,
   ⟨194,127,24⟩,⟨194,137,24⟩,⟨194,154,24⟩,⟨194,156,24⟩,⟨194,159,24⟩,
   ⟨194,164,24⟩,⟨194,166,24⟩,⟨194,169,10⟩,⟨194,172,10⟩,⟨194,179,10⟩]

def planM17 : List Slot :=
  [⟨0,194,10⟩,⟨0,194,10⟩,⟨0,194,10⟩,⟨0,194,10⟩,⟨0,194,10⟩,
   ⟨0,194,10⟩,⟨0,194,10⟩,⟨0,194,10⟩,⟨8,194,10⟩,⟨34,0,10⟩,
   ⟨34,0,10⟩,⟨39,0,10⟩,⟨46,0,10⟩,⟨46,2,0⟩,⟨82,6,0⟩,
   ⟨82,188,0⟩,⟨87,194,0⟩,⟨87,194,0⟩,⟨87,194,0⟩,⟨89,194,0⟩,
   ⟨93,194,0⟩,⟨93,111,10⟩,⟨94,122,10⟩,⟨94,123,10⟩,⟨99,126,10⟩,
   ⟨107,128,10⟩,⟨107,134,10⟩,⟨111,140,10⟩,⟨113,140,10⟩,⟨116,143,10⟩,
   ⟨123,144,10⟩,⟨124,145,10⟩,⟨131,164,10⟩,⟨131,171,10⟩,⟨135,176,10⟩,
   ⟨135,184,10⟩,⟨147,184,10⟩,⟨147,194,10⟩,⟨149,194,10⟩,⟨149,194,10⟩,
   ⟨153,194,10⟩,⟨157,194,10⟩,⟨157,194,10⟩,⟨160,194,10⟩,⟨163,194,10⟩,
   ⟨168,194,10⟩,⟨174,194,10⟩,⟨174,194,10⟩,⟨179,194,10⟩,⟨179,194,10⟩,
   ⟨182,194,10⟩,⟨193,27,24⟩,⟨194,29,24⟩,⟨194,48,24⟩,⟨194,58,24⟩,
   ⟨194,85,24⟩,⟨194,96,24⟩,⟨194,107,24⟩,⟨194,111,24⟩,⟨194,111,24⟩]

theorem female (k : Nat) (p : List Slot) (pm : sameMargins k planF13 p) (ok : valid p) :
    (k:Int)*173 - 14*count p ≤ amount twice p :=
  priced fu fv 14 twice femalePrice planF13 p k pm ok 173 (by decide)

theorem male (k : Nat) (p : List Slot) (pm : sameMargins k planM17 p) (ok : valid p) :
    (k:Int)*170 - 10*count p ≤ amount joint p :=
  priced mu mv 10 joint malePrice planM17 p k pm ok 170 (by decide)

def three (e : Slot) : Bool := decide
  ((e.s = 0 ∨ e.s = 10 ∨ e.s = 24) ∧ e.x ≠ e.s ∧ e.y ≠ e.s)

/-- The three plans have the asserted sums. Every start is one of the three
    specified ages and avoids equality with a projected event. -/
theorem plans :
    planF12.length = 60 ∧ planF13.length = 60 ∧ planM17.length = 60 ∧
    planF12.map Slot.x = planF13.map Slot.x ∧
    planF12.map Slot.y = planF13.map Slot.y ∧
    planF12.all three = true ∧ planF13.all three = true ∧ planM17.all three = true ∧
    count planF12 = 12 ∧ amount joint planF12 = 998 ∧ amount gap planF12 = 1991 ∧
    count planF13 = 13 ∧ amount joint planF13 = 984 ∧ amount gap planF13 = 1977 ∧
    count planM17 = 17 ∧ amount joint planM17 = 0 ∧ amount gap planM17 = 1417 := by
  repeat' apply And.intro
  all_goals decide

theorem required (k : Nat) (p : List Slot) :
    (sameMargins k planF13 p → valid p → amount twice p ≤ 0 →
       173*(60*(k:Int)) ≤ 840*count p) ∧
    (sameMargins k planM17 p → valid p → amount joint p ≤ 0 →
       17*(60*(k:Int)) ≤ 60*count p) := by
  constructor
  · intro pm ok fail
    have b := female k p pm ok
    omega
  · intro pm ok fail
    have b := male k p pm ok
    omega

end Reference
