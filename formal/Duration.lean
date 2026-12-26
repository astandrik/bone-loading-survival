module
public import Init

/-!
# Fixed duration. Integer and endpoint shifts, and the real-knot closure.

A closed knot means the contribution immediately below s is permitted as
an extra choice, provided 0 < s. Values of the durations are continuous,
but entry flags are evaluated from below in that case.

The three upper/lower formulations use only Int inequalities. The relation
between the knot closure and the real-shift infimum is proved in the paper.
-/
public section
namespace Duration

inductive Mode where
  | whole | endpoints | knots
  deriving DecidableEq

structure Slot where
  x : Int
  y : Int
  s : Int
  left : Bool

def valid (mode : Mode) (w h : Int) (e : Slot) : Bool := decide (
  0 ≤ e.x ∧ e.x ≤ w+h ∧ 0 ≤ e.y ∧ e.y ≤ w+h ∧ 0 ≤ e.s ∧ e.s ≤ h ∧
  (e.left = true → mode = .knots ∧ 0 < e.s) ∧
  (mode = .endpoints → e.s = 0 ∨ e.s = h))

def enters (e : Slot) : Bool := decide (
   (e.s < e.x ∧ e.s < e.y) ∨ (e.left = true ∧ e.s ≤ e.x ∧ e.s ≤ e.y))

def days (w x s : Int) : Int := min w (max (x-s) 0)
def gap (w : Int) (e : Slot) := days w e.y e.s - days w e.x e.s
def joint (w : Int) (e : Slot) := if enters e then gap w e else 0
def single (w : Int) (e : Slot) := gap w e - joint w e

def J (mode : Mode) (h y : Int) :=
  match mode with
  | .whole => min h (y-1)
  | .endpoints => if y>h then h else 0
  | .knots => min h y

/-- A special case of the level-set prices: G = [0,tau).
The fit can be checked without relying on the rank selection algorithm. -/
def control (w h c t x : Int) :=
  if x ≤ h then w else max c (min x w) + max (x-w-t) 0

def treated (mode : Mode) (w h c t y : Int) :=
  if y = 0 then c else if y ≤ w then y - min (J mode h y) t
  else w - max (t+w-y) 0

def eX (w h eta x : Int) := if x ≤ h then w else max (eta+h-x) 0
def eY (eta y : Int) := if y = 0 then -eta else 0

private theorem shift (k : Mode) (w h : Int) (e : Slot)
    (ok : valid k w h e = true) (inpair : enters e = true) :
    0 < e.y ∧ e.s ≤ e.x ∧ e.s ≤ e.y ∧ e.s ≤ J k h e.y := by
  simp only [valid, enters, decide_eq_true_eq] at ok inpair
  obtain ⟨_,_,_,_,hs,lim,left,last⟩ := ok
  rcases inpair with pair | tied
  · cases k with
    | whole => simp only [J]; omega
    | knots => simp only [J]; omega
    | endpoints =>
      have ends := last rfl
      simp only [J]
      split <;> omega
  · obtain ⟨a,b⟩ := left tied.1
    subst k
    simp only [J]
    omega

private theorem noentry (k : Mode) (w h : Int) (e : Slot)
    (ok : valid k w h e = true) (out : enters e = false) :
    e.x ≤ h ∨ e.y ≤ e.s := by
  simp only [valid, enters, decide_eq_true_eq, decide_eq_false_iff_not] at ok out
  omega

private theorem Jpos (k : Mode) (h y : Int) (hh : 0 ≤ h) (hy : 0 < y) :
    0 ≤ J k h y := by
  cases k <;> simp [J] <;> repeat' first | omega | split

theorem jointPrice (k : Mode) (w h c t : Int) (e : Slot)
    (hh : 0 ≤ h) (hw : h ≤ w) (hc : h ≤ c) (cw : c ≤ w)
    (ht : 0 ≤ t) (ok : valid k w h e = true) :
    treated k w h c t e.y - control w h c t e.x ≤ joint w e := by
  have ok' := ok
  simp only [valid, decide_eq_true_eq] at ok'
  cases branch : enters e with
  | true =>
    obtain ⟨hy,hx,sy,js⟩ := shift k w h e ok branch
    have jp := Jpos k h e.y hh hy
    have hzero : e.y ≠ 0 := by omega
    simp only [joint, branch, ite_true, gap, days, treated, control, ite_eq_right hzero]
    repeat' first | omega | split
  | false =>
    have he := noentry k w h e ok branch
    have jp : e.y ≠ 0 → 0 ≤ J k h e.y :=
      fun _ ↦ Jpos k h e.y hh (by omega)
    simp only [joint, branch, Bool.false_eq_true, ite_false, treated, control]
    repeat' first | omega | split

theorem singlePrice (k : Mode) (w h eta : Int) (e : Slot)
    (_hh : 0 ≤ h) (hw : h ≤ w) (he : eta ≤ w) (ok : valid k w h e = true) :
    single w e ≤ eX w h eta e.x + eY eta e.y := by
  have ok' := ok
  simp only [valid, decide_eq_true_eq] at ok'
  cases branch : enters e with
  | true =>
    have hy := (shift k w h e ok branch).1
    simp only [single, joint, branch, ite_true, eX, eY]
    repeat' first | omega | split
  | false =>
    have bad := noentry k w h e ok branch
    simp only [single, joint, branch, Bool.false_eq_true, ite_false, eX, eY, gap, days]
    repeat' first | omega | split


def total (f : Slot → Int) (xs : List Slot) := (xs.map f).sum
def sum (f : Int → Int) (xs : List Int) := (xs.map f).sum

private theorem perm {xs ys : List Int} (f : Int → Int) (p : xs.Perm ys) :
    sum f xs = sum f ys := by
  unfold sum
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sumPrices (k : Mode) (w h c t eta : Int)
    (hh : 0 ≤ h) (hw : h ≤ w) (hc : h ≤ c) (cw : c ≤ w)
    (ht : 0 ≤ t) (he : eta ≤ w) (rows : List Slot)
    (ok : rows.all (valid k w h) = true) :
    (sum (treated k w h c t) (rows.map Slot.y) -
     sum (control w h c t) (rows.map Slot.x) ≤ total (joint w) rows) ∧
    (total (single w) rows ≤ sum (eX w h eta) (rows.map Slot.x) +
                         sum (eY eta) (rows.map Slot.y)) := by
  induction rows with
  | nil => simp [sum, total]
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have a := jointPrice k w h c t e hh hw hc cw ht ok.1
    have b := singlePrice k w h eta e hh hw he ok.1
    have ab := ih ok.2
    simp only [total, sum, List.map_cons, List.sum_cons] at ab ⊢
    omega

/-- A complete finite optimization claim about a fixed numerical example.
The listed plan is feasible, with the specified two totals, and every
competing permutation obeys both inequalities in this mode. -/
def exactExample (k : Mode) (p : List Slot) (M E : Int) :=
    p.length = 60 ∧ p.all (valid k 170 24) = true ∧
    total (joint 170) p = M ∧ total (single 170) p = E ∧
    ∀ r : List Slot, (r.map Slot.x).Perm (p.map Slot.x) →
      (r.map Slot.y).Perm (p.map Slot.y) → r.all (valid k 170 24) = true →
      M ≤ total (joint 170) r ∧ total (single 170) r ≤ E

private theorem byPrices (k : Mode) (p : List Slot) (M E c t eta : Int)
    (hc : 24 ≤ c) (cw : c ≤ 170) (ht : 0 ≤ t) (he : eta ≤ 170)
    (n : p.length = 60) (ok : p.all (valid k 170 24) = true)
    (pm : total (joint 170) p = M) (pe : total (single 170) p = E)
    (lm : sum (treated k 170 24 c t) (p.map Slot.y) -
         sum (control 170 24 c t) (p.map Slot.x) = M)
    (le : sum (eX 170 24 eta) (p.map Slot.x) + sum (eY eta) (p.map Slot.y) = E) :
    exactExample k p M E := by
  refine ⟨n,ok,pm,pe,?_⟩
  intro r rx ry rv
  have z := sumPrices k 170 24 c t eta (by decide) (by decide) hc cw ht he r rv
  rw [perm _ ry,perm _ rx,perm _ rx,perm _ ry,lm,le] at z
  exact z


def pFWhole : List Slot :=
  [⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,
   ⟨7,194,7,false⟩,⟨23,194,23,false⟩,⟨37,0,24,false⟩,⟨48,194,0,false⟩,
   ⟨48,194,0,false⟩,⟨64,194,0,false⟩,⟨72,194,0,false⟩,⟨79,194,0,false⟩,
   ⟨86,194,0,false⟩,⟨91,194,0,false⟩,⟨91,194,0,false⟩,⟨91,194,0,false⟩,
   ⟨99,194,0,false⟩,⟨99,194,0,false⟩,⟨104,194,0,false⟩,⟨104,194,0,false⟩,
   ⟨105,194,0,false⟩,⟨105,194,0,false⟩,⟨109,194,0,false⟩,⟨116,194,0,false⟩,
   ⟨116,194,0,false⟩,⟨117,194,0,false⟩,⟨117,194,0,false⟩,⟨123,194,0,false⟩,
   ⟨127,194,0,false⟩,⟨131,194,0,false⟩,⟨132,194,0,false⟩,⟨135,194,0,false⟩,
   ⟨143,194,0,false⟩,⟨145,194,0,false⟩,⟨153,194,0,false⟩,⟨154,194,0,false⟩,
   ⟨166,194,0,false⟩,⟨166,194,0,false⟩,⟨174,194,0,false⟩,⟨177,194,0,false⟩,
   ⟨177,192,0,false⟩,⟨180,191,0,false⟩,⟨180,182,0,false⟩,⟨181,2,1,false⟩,
   ⟨182,13,12,false⟩,⟨190,33,20,false⟩,⟨194,47,24,false⟩,⟨194,76,24,false⟩,
   ⟨194,108,24,false⟩,⟨194,127,24,false⟩,⟨194,137,24,false⟩,⟨194,154,24,false⟩,
   ⟨194,156,24,false⟩,⟨194,159,24,false⟩,⟨194,164,24,false⟩,⟨194,166,24,false⟩,
   ⟨194,169,24,false⟩,⟨194,181,24,false⟩,⟨194,179,24,false⟩,⟨194,172,24,false⟩]

theorem boundFWhole : exactExample .whole pFWhole (618) 1007 := by
  apply byPrices .whole pFWhole (618) 1007 37 11 13
  all_goals decide

def pFClosure : List Slot :=
  [⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,
   ⟨7,194,7,false⟩,⟨23,194,23,false⟩,⟨37,0,24,false⟩,⟨48,194,0,false⟩,
   ⟨48,194,0,false⟩,⟨64,194,0,false⟩,⟨72,194,0,false⟩,⟨79,194,0,false⟩,
   ⟨86,194,0,false⟩,⟨91,194,0,false⟩,⟨91,194,0,false⟩,⟨91,194,0,false⟩,
   ⟨99,194,0,false⟩,⟨99,194,0,false⟩,⟨104,194,0,false⟩,⟨104,194,0,false⟩,
   ⟨105,194,0,false⟩,⟨105,194,0,false⟩,⟨109,194,0,false⟩,⟨116,194,0,false⟩,
   ⟨116,194,0,false⟩,⟨117,194,0,false⟩,⟨117,194,0,false⟩,⟨123,194,0,false⟩,
   ⟨127,194,0,false⟩,⟨131,194,0,false⟩,⟨132,194,0,false⟩,⟨135,194,0,false⟩,
   ⟨143,194,0,false⟩,⟨145,194,0,false⟩,⟨153,194,0,false⟩,⟨154,194,0,false⟩,
   ⟨166,194,0,false⟩,⟨166,194,0,false⟩,⟨174,194,0,false⟩,⟨177,194,0,false⟩,
   ⟨177,192,0,false⟩,⟨180,191,0,false⟩,⟨180,182,0,false⟩,⟨181,2,2,true⟩,
   ⟨182,13,12,false⟩,⟨190,33,20,false⟩,⟨194,47,24,false⟩,⟨194,76,24,false⟩,
   ⟨194,108,24,false⟩,⟨194,127,24,false⟩,⟨194,137,24,false⟩,⟨194,154,24,false⟩,
   ⟨194,156,24,false⟩,⟨194,159,24,false⟩,⟨194,164,24,false⟩,⟨194,166,24,false⟩,
   ⟨194,169,24,false⟩,⟨194,181,24,false⟩,⟨194,179,24,false⟩,⟨194,172,24,false⟩]

theorem boundFClosure : exactExample .knots pFClosure (617) 1007 := by
  apply byPrices .knots pFClosure (617) 1007 37 11 13
  all_goals decide

def pFEnds : List Slot :=
  [⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,
   ⟨7,194,24,false⟩,⟨23,194,24,false⟩,⟨37,0,24,false⟩,⟨48,194,0,false⟩,
   ⟨48,194,0,false⟩,⟨64,194,0,false⟩,⟨72,194,0,false⟩,⟨79,194,0,false⟩,
   ⟨86,194,0,false⟩,⟨91,194,0,false⟩,⟨91,194,0,false⟩,⟨91,194,0,false⟩,
   ⟨99,194,0,false⟩,⟨99,194,0,false⟩,⟨104,194,0,false⟩,⟨104,194,0,false⟩,
   ⟨105,194,0,false⟩,⟨105,194,0,false⟩,⟨109,194,0,false⟩,⟨116,194,0,false⟩,
   ⟨116,194,0,false⟩,⟨117,194,0,false⟩,⟨117,194,0,false⟩,⟨123,194,0,false⟩,
   ⟨127,194,0,false⟩,⟨131,194,0,false⟩,⟨132,194,0,false⟩,⟨135,194,0,false⟩,
   ⟨143,194,0,false⟩,⟨145,194,0,false⟩,⟨153,194,0,false⟩,⟨154,194,0,false⟩,
   ⟨166,194,0,false⟩,⟨166,194,0,false⟩,⟨174,194,0,false⟩,⟨177,194,0,false⟩,
   ⟨177,192,0,false⟩,⟨180,191,0,false⟩,⟨180,182,0,false⟩,⟨181,2,0,false⟩,
   ⟨182,13,0,false⟩,⟨190,33,24,false⟩,⟨194,47,24,false⟩,⟨194,76,24,false⟩,
   ⟨194,108,24,false⟩,⟨194,127,24,false⟩,⟨194,137,24,false⟩,⟨194,154,24,false⟩,
   ⟨194,156,24,false⟩,⟨194,159,24,false⟩,⟨194,164,24,false⟩,⟨194,166,24,false⟩,
   ⟨194,169,24,false⟩,⟨194,181,24,false⟩,⟨194,179,24,false⟩,⟨194,172,24,false⟩]

theorem boundFEnds : exactExample .endpoints pFEnds (631) 1007 := by
  apply byPrices .endpoints pFEnds (631) 1007 37 12 13
  all_goals decide

def pMWhole : List Slot :=
  [⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,
   ⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,
   ⟨8,194,8,false⟩,⟨34,0,24,false⟩,⟨34,0,24,false⟩,⟨39,0,24,false⟩,
   ⟨46,0,24,false⟩,⟨46,194,0,false⟩,⟨82,194,0,false⟩,⟨82,194,0,false⟩,
   ⟨87,194,0,false⟩,⟨87,194,0,false⟩,⟨87,194,0,false⟩,⟨89,194,0,false⟩,
   ⟨93,194,0,false⟩,⟨93,194,0,false⟩,⟨94,194,0,false⟩,⟨94,194,0,false⟩,
   ⟨99,194,0,false⟩,⟨107,194,0,false⟩,⟨107,194,0,false⟩,⟨111,194,0,false⟩,
   ⟨113,194,0,false⟩,⟨116,194,0,false⟩,⟨123,194,0,false⟩,⟨124,194,0,false⟩,
   ⟨131,188,0,false⟩,⟨131,184,0,false⟩,⟨135,184,0,false⟩,⟨135,176,0,false⟩,
   ⟨147,171,0,false⟩,⟨147,2,0,false⟩,⟨149,6,0,false⟩,⟨149,27,0,false⟩,
   ⟨153,29,0,false⟩,⟨157,48,0,false⟩,⟨157,58,0,false⟩,⟨160,85,0,false⟩,
   ⟨163,96,0,false⟩,⟨168,107,0,false⟩,⟨174,111,4,false⟩,⟨174,111,4,false⟩,
   ⟨179,111,9,false⟩,⟨179,122,9,false⟩,⟨182,123,12,false⟩,⟨193,126,23,false⟩,
   ⟨194,128,24,false⟩,⟨194,134,24,false⟩,⟨194,140,24,false⟩,⟨194,140,24,false⟩,
   ⟨194,143,24,false⟩,⟨194,144,24,false⟩,⟨194,145,24,false⟩,⟨194,164,24,false⟩]

theorem boundMWhole : exactExample .whole pMWhole (-169) 1473 := by
  apply byPrices .whole pMWhole (-169) 1473 46 0 22
  all_goals decide

def pMClosure : List Slot :=
  [⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,
   ⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,
   ⟨8,194,8,false⟩,⟨34,0,24,false⟩,⟨34,0,24,false⟩,⟨39,0,24,false⟩,
   ⟨46,0,24,false⟩,⟨46,194,0,false⟩,⟨82,194,0,false⟩,⟨82,194,0,false⟩,
   ⟨87,194,0,false⟩,⟨87,194,0,false⟩,⟨87,194,0,false⟩,⟨89,194,0,false⟩,
   ⟨93,194,0,false⟩,⟨93,194,0,false⟩,⟨94,194,0,false⟩,⟨94,194,0,false⟩,
   ⟨99,194,0,false⟩,⟨107,194,0,false⟩,⟨107,194,0,false⟩,⟨111,194,0,false⟩,
   ⟨113,194,0,false⟩,⟨116,194,0,false⟩,⟨123,194,0,false⟩,⟨124,194,0,false⟩,
   ⟨131,188,0,false⟩,⟨131,184,0,false⟩,⟨135,184,0,false⟩,⟨135,176,0,false⟩,
   ⟨147,171,0,false⟩,⟨147,2,0,false⟩,⟨149,6,0,false⟩,⟨149,27,0,false⟩,
   ⟨153,29,0,false⟩,⟨157,48,0,false⟩,⟨157,58,0,false⟩,⟨160,85,0,false⟩,
   ⟨163,96,0,false⟩,⟨168,107,0,false⟩,⟨174,111,4,false⟩,⟨174,111,4,false⟩,
   ⟨179,111,9,false⟩,⟨179,122,9,false⟩,⟨182,123,12,false⟩,⟨193,126,23,false⟩,
   ⟨194,128,24,false⟩,⟨194,134,24,false⟩,⟨194,140,24,false⟩,⟨194,140,24,false⟩,
   ⟨194,143,24,false⟩,⟨194,144,24,false⟩,⟨194,145,24,false⟩,⟨194,164,24,false⟩]

theorem boundMClosure : exactExample .knots pMClosure (-169) 1473 := by
  apply byPrices .knots pMClosure (-169) 1473 46 0 22
  all_goals decide

def pMEnds : List Slot :=
  [⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,
   ⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,⟨0,194,0,false⟩,
   ⟨8,194,24,false⟩,⟨34,0,24,false⟩,⟨34,0,24,false⟩,⟨39,0,24,false⟩,
   ⟨46,0,24,false⟩,⟨46,194,0,false⟩,⟨82,194,0,false⟩,⟨82,194,0,false⟩,
   ⟨87,194,0,false⟩,⟨87,194,0,false⟩,⟨87,194,0,false⟩,⟨89,194,0,false⟩,
   ⟨93,194,0,false⟩,⟨93,194,0,false⟩,⟨94,194,0,false⟩,⟨94,194,0,false⟩,
   ⟨99,194,0,false⟩,⟨107,194,0,false⟩,⟨107,194,0,false⟩,⟨111,194,0,false⟩,
   ⟨113,194,0,false⟩,⟨116,194,0,false⟩,⟨123,194,0,false⟩,⟨124,194,0,false⟩,
   ⟨131,188,0,false⟩,⟨131,184,0,false⟩,⟨135,184,0,false⟩,⟨135,176,0,false⟩,
   ⟨147,171,0,false⟩,⟨147,2,0,false⟩,⟨149,6,0,false⟩,⟨149,27,0,false⟩,
   ⟨153,29,0,false⟩,⟨157,48,0,false⟩,⟨157,58,0,false⟩,⟨160,85,0,false⟩,
   ⟨163,96,0,false⟩,⟨168,107,0,false⟩,⟨174,111,24,false⟩,⟨174,111,24,false⟩,
   ⟨179,111,24,false⟩,⟨179,122,24,false⟩,⟨182,123,24,false⟩,⟨193,126,24,false⟩,
   ⟨194,128,24,false⟩,⟨194,134,24,false⟩,⟨194,140,24,false⟩,⟨194,140,24,false⟩,
   ⟨194,143,24,false⟩,⟨194,144,24,false⟩,⟨194,145,24,false⟩,⟨194,164,24,false⟩]

theorem boundMEnds : exactExample .endpoints pMEnds (-169) 1473 := by
  apply byPrices .endpoints pMEnds (-169) 1473 46 0 22
  all_goals decide

end Duration
