module
public import Init

/-!
# Delayed start with a fixed follow-up span

The assumptions concern empirical marginal lists with copies of every record.
The variable shift is shared by both members of a pair. Ties do not enter.
The price bound is general. The two final constants concern the projected
female event ages in the audit, in days after 720 and capped at 194.
-/
public section
namespace Budget

structure Pair where
  x : Int
  y : Int
  s : Int

def days (w x s : Int) := min w (max (x-s) 0)

def cost (w : Int) (e : Pair) :=
  if e.s < e.x ∧ e.s < e.y then days w e.y e.s - days w e.x e.s
  else -(days w e.y e.s - days w e.x e.s)

def moved (e : Pair) : Int := if e.s = 0 then 0 else 1

def credit (w v y : Int) : Int :=
  if y ≤ 0 then 2 * v else min w y

def charge (w h v lam x : Int) : Int :=
  if x ≤ 0 then 2*w else
    max (max (min w x) (2*v-min w x)) (if x ≤ h then 2*w-lam else 0)

/-- An affine lower bound on the doubled majority margin with a shift penalty. -/
theorem price (w h v lam : Int) (e : Pair)
    (hh : 0 ≤ h) (hw : h ≤ w) (hv : 2*v ≤ w) (hl : h ≤ lam)
    (hs : 0 ≤ e.s) (hu : e.s ≤ h) :
    credit w v e.y - charge w h v lam e.x - lam * moved e ≤ cost w e := by
  by_cases zero : e.s = 0
  · simp only [cost, moved, zero, ite_true, Int.mul_zero, Int.sub_zero, days]
    unfold credit charge
    repeat' first | omega | split
  simp only [moved, ite_eq_right zero, Int.mul_one]
  have nonneg : 0 ≤ charge w h v lam e.x := by
    unfold charge
    repeat' first | omega | split
  by_cases early : e.x ≤ h
  · have lo : 2*w-lam ≤ charge w h v lam e.x := by
      unfold charge
      repeat' first | omega | split
    have hi : credit w v e.y ≤ w := by unfold credit; split <;> omega
    have lower : -w ≤ cost w e := by
      unfold cost days
      split <;> omega
    omega
  have tx : min w e.x ≤ charge w h v lam e.x := by
    unfold charge
    repeat' first | omega | split
  have off : 2*v-min w e.x ≤ charge w h v lam e.x := by
    unfold charge
    repeat' first | omega | split
  have pos : e.s < e.x := by omega
  simp only [cost, pos, true_and, days]
  unfold credit
  repeat' first | omega | split

def total (f : Int → Int) (xs : List Int) := (xs.map f).sum

theorem aggregate (w h v lam : Int)
    (hh : 0 ≤ h) (hw : h ≤ w) (hv : 2*v ≤ w) (hl : h ≤ lam)
    (rows : List Pair) (ok : ∀ e ∈ rows, 0 ≤ e.s ∧ e.s ≤ h) :
    total (credit w v) (rows.map Pair.y) -
      total (charge w h v lam) (rows.map Pair.x) -
      lam * (rows.map moved).sum ≤ (rows.map (cost w)).sum := by
  induction rows with
  | nil => simp [total]
  | cons e rows ih =>
    have he := ok e (by simp)
    have first := price w h v lam e hh hw hv hl he.1 he.2
    have rest := ih (fun f hf ↦ ok f (List.mem_cons_of_mem _ hf))
    simp only [total, List.map_cons, List.sum_cons, Int.mul_add] at rest ⊢
    omega

def copies (xs : List Int) : Nat → List Int
  | 0 => []
  | k+1 => xs ++ copies xs k

private theorem same {xs ys : List Int} (f : Int → Int) (p : xs.Perm ys) :
    total f xs = total f ys := by
  unfold total
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem copied (f : Int → Int) (xs : List Int) (k : Nat) :
    total f (copies xs k) = (k : Int) * total f xs := by
  induction k with
  | zero => simp [total, copies]
  | succ k ih =>
    unfold total at *
    rw [copies, List.map_append, List.sum_append_int, ih, Int.natCast_succ,
        Int.add_mul, Int.one_mul, Int.add_comm]

/-- The two projections are independently checked against inputs/ages.csv. -/
def control : List Int :=
  [0,0,0,0,7,23,37,48,48,64,72,79,86,91,91,91,99,99,104,104,
   105,105,109,116,116,117,117,123,127,131,132,135,143,145,153,
   154,166,166,174,177,177,180,180,181,182,190,194,194,194,194,
   194,194,194,194,194,194,194,194,194,194]

def loaded : List Int :=
  [0,2,13,33,47,76,108,127,137,154,156,159,164,166,169,172,
   179,181,182,191,192,194,194,194,194,194,194,194,194,194,
   194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,
   194,194,194,194,194,194,194,194,194,194,194,194,194,194,194]

private theorem dataPrice (k : Nat) (rows : List Pair)
    (px : (rows.map Pair.x).Perm (copies control k))
    (py : (rows.map Pair.y).Perm (copies loaded k))
    (ok : ∀ e ∈ rows, 0 ≤ e.s ∧ e.s ≤ 24)
    (v lam base : Int) (hv : 2*v ≤ 170) (hl : 24 ≤ lam)
    (eq : total (credit 170 v) loaded - total (charge 170 24 v lam) control = base) :
    (k : Int) * base - lam * (rows.map moved).sum ≤ (rows.map (cost 170)).sum := by
  have a := aggregate 170 24 v lam (by decide) (by decide) hv hl rows ok
  rw [same _ py, same _ px, copied, copied, ← Int.mul_sub, eq] at a
  exact a

/-- For any k-fold female margins and integer dates, both lower lines hold. -/
theorem bounds (k : Nat) (rows : List Pair)
    (px : (rows.map Pair.x).Perm (copies control k))
    (py : (rows.map Pair.y).Perm (copies loaded k))
    (ok : ∀ e ∈ rows, 0 ≤ e.s ∧ e.s ≤ 24) :
    max ((k:Int)*572-317*(rows.map moved).sum)
        ((k:Int)*528-273*(rows.map moved).sum) ≤ (rows.map (cost 170)).sum := by
  have a := dataPrice k rows px py ok 15 317 572 (by decide) (by decide) (by decide)
  have b := dataPrice k rows px py ok 37 273 528 (by decide) (by decide) (by decide)
  omega

/-- A failure of strict majority needs at least 44/1365 of 60*k delayed slots. -/
theorem necessary (k : Nat) (rows : List Pair)
    (px : (rows.map Pair.x).Perm (copies control k))
    (py : (rows.map Pair.y).Perm (copies loaded k))
    (ok : ∀ e ∈ rows, 0 ≤ e.s ∧ e.s ≤ 24)
    (fail : (rows.map (cost 170)).sum ≤ 0) :
    44 * (60 * (k:Int)) ≤ 1365 * (rows.map moved).sum := by
  have h := bounds k rows px py ok
  omega

end Budget
