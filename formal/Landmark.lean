module
public import Init

/-!
# Movable common landmarks on the integer grid

Times x,y are clipped to [0,H] after subtracting the earliest allowed landmark.
The upper limit on the shift is h. Distinct outcomes need not be ordered.
For r = p/(p+q), the score below is (p+q) times M-rD for one pair.
The statements concern integer times and nonnegative integer coefficients.
-/
public section
namespace Landmark

/-- Credit for the second outcome less credit for the first. -/
def gap (x y s : Int) := max (y - s) 0 - max (x - s) 0

/-- The scaled contribution at a specified shift, using strict entry. -/
def score (p q x y s : Int) :=
  if s < x ∧ s < y then q * gap x y s else p * (-gap x y s)

/-- Price of the best available route for the two clipped ages. -/
def best (p q x y h : Int) :=
  if y = 0 then p * max (x - h) 0
  else if x ≤ h then min (q * (y - x)) (p * (x - y))
  else q * (y - x)

/-- One date attaining the least cost. -/
def choose (x y h : Int) :=
  if y = 0 then h else if x ≤ h ∧ x < y then x else 0

/-- All admissible dates have score at least the route value. -/
theorem lower (p q x y h s : Int) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (_hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (hu : s ≤ h) :
    best p q x y h ≤ score p q x y s := by
  by_cases ez : y = 0
  · subst y
    have h1 : ¬(s < x ∧ s < 0) := by omega
    simp only [best, score, ite_true, ite_eq_right h1, gap]
    apply Int.mul_le_mul_of_nonneg_left _ hp
    omega
  by_cases alive : s < x ∧ s < y
  · have eq : gap x y s = y - x := by unfold gap; omega
    simp only [best, score, ite_eq_right ez, ite_eq_left alive, eq]
    split <;> omega
  simp only [best, score, ite_eq_right ez, ite_eq_right alive]
  by_cases ord : x < y
  · have h1 : x ≤ h := by omega
    rw [ite_eq_left h1]
    apply Int.le_trans (Int.min_le_right _ _)
    apply Int.mul_le_mul_of_nonneg_left _ hp
    unfold gap
    omega
  · have left : q * (y - x) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos hq (by omega)
    have right : 0 ≤ p * (-gap x y s) :=
      Int.mul_nonneg hp (by unfold gap; omega)
    split <;> omega

/-- The same choice of date works at every nonnegative p,q. -/
theorem attain (p q x y h : Int) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 ≤ h) :
    0 ≤ choose x y h ∧ choose x y h ≤ h ∧
    score p q x y (choose x y h) = best p q x y h := by
  by_cases ez : y = 0
  · subst y
    have h1 : ¬(h < x ∧ h < 0) := by omega
    simp only [choose, best, score, ite_true, ite_eq_right h1, gap]
    rw [show max (0 - h) 0 = 0 by omega]
    simp [hh]
  by_cases early : x ≤ h ∧ x < y
  · have neg : p * (x - y) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos hp (by omega)
    have pos : 0 ≤ q * (y - x) := Int.mul_nonneg hq (by omega)
    have h1 : ¬(x < x ∧ x < y) := by omega
    have eq : -gap x y x = x - y := by unfold gap; omega
    simp only [choose, best, score, ite_eq_right ez, ite_eq_left early, ite_eq_left early.1,
      ite_eq_right h1, eq]
    omega
  · have pos : 0 < x ∧ 0 < y := by omega
    have eq : gap x y 0 = y - x := by unfold gap; omega
    simp only [choose, best, score, ite_eq_right ez, ite_eq_right early, ite_eq_left pos, eq]
    by_cases inside : x ≤ h
    · have h1 : q * (y - x) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos hq (by omega)
      have h2 : 0 ≤ p * (x - y) := Int.mul_nonneg hp (by omega)
      rw [ite_eq_left inside]
      omega
    · rw [ite_eq_right inside]
      omega

/-- Integer edge identity as a minimum over actual feasible dates. -/
theorem leastCost (p q x y h : Int) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 ≤ h) :
    (∀ s : Int, 0 ≤ s → s ≤ h → best p q x y h ≤ score p q x y s) ∧
    (∃ s : Int, 0 ≤ s ∧ s ≤ h ∧ score p q x y s = best p q x y h) :=
  ⟨fun s hs hu ↦ lower p q x y h s hp hq hx hy hs hu,
   choose x y h, attain p q x y h hp hq hx hy hh⟩

/-- Adding a common label price to one side and subtracting from the other
    gives a lower bound. Only permitted labels impose constraints. -/
theorem price (p q x y h s a b v w : Int) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (hu : s ≤ h)
    (rowA : a ≤ -(q*x)) (rowB : x ≤ h → a ≤ p*x - v)
    (rowC : a ≤ p * max (x-h) 0 - w)
    (colA : y > 0 → b ≤ q*y) (colB : y > 0 → b ≤ v - p*y)
    (colC : y = 0 → b ≤ w) :
    a + b ≤ score p q x y s := by
  apply Int.le_trans _ (lower p q x y h s hp hq hx hy hs hu)
  unfold best
  rw [Int.mul_sub, Int.mul_sub]
  by_cases e : y = 0
  · have := colC e
    rw [ite_eq_left e]
    omega
  have u := colA (by omega)
  have t := colB (by omega)
  rw [ite_eq_right e]
  by_cases low : x ≤ h
  · have := rowB low
    rw [ite_eq_left low]
    omega
  · rw [ite_eq_right low]
    omega

/-- A row consists of the clipped times, common shift and the two certified costs. -/
structure Row where
  x : Int
  y : Int
  shift : Int
  a : Int
  b : Int

/-- Conditions at a single realization of a pair. A row price must work
    for all feasible realizations to give a uniform bound. -/
def feasible (p q h v w : Int) (e : Row) : Prop :=
  0 ≤ e.x ∧ 0 ≤ e.y ∧ 0 ≤ e.shift ∧ e.shift ≤ h ∧
  e.a ≤ -(q*e.x) ∧ (e.x ≤ h → e.a ≤ p*e.x - v) ∧
  e.a ≤ p * max (e.x-h) 0 - w ∧ (e.y > 0 → e.b ≤ q*e.y) ∧
  (e.y > 0 → e.b ≤ v - p*e.y) ∧ (e.y = 0 → e.b ≤ w)

/-- Sum a certificate over an arbitrary list of admissible paired records. -/
theorem aggregate (p q h v w : Int) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (rows : List Row) (ok : ∀ e ∈ rows, feasible p q h v w e) :
    (rows.map (fun e ↦ e.a + e.b)).sum ≤
      (rows.map (fun e ↦ score p q e.x e.y e.shift)).sum := by
  induction rows with
  | nil => simp
  | cons e es ih =>
    obtain ⟨hx, hy, hs, hu, a, b, c, d, f, g⟩ := ok e (by simp)
    have he := price p q e.x e.y h e.shift e.a e.b v w hp hq hx hy hs hu a b c d f g
    have tail := ih (fun k hk ↦ ok k (List.mem_cons_of_mem _ hk))
    simp only [List.map_cons, List.sum_cons]
    exact Int.add_le_add he tail

/-- The denominator bound uses the largest admissible shift for X only. -/
theorem denom (x y h s : Int) (_hs : 0 ≤ s) (hu : s ≤ h) :
    y - max h x ≤ gap x y s := by
  unfold gap
  omega

end Landmark
