module
public import Init

/-!
# One split for the residual assignment, finite integer formulation

The row level is t. A height column pays min(t,a) and a fee column pays
max(t-b,0). Activating the latter replaces it by t-b, leaving zero when
inactive. We prove existence of an ordered improvement for every input list.
-/
public section
namespace Split

structure Item where
  fee : Bool
  level : Nat
  deriving DecidableEq

structure Slot where
  t : Nat
  item : Item
  on : Bool
  deriving DecidableEq

def initial (p : Slot) : Slot := ⟨p.t,p.item,decide (p.item.level < p.t)⟩
def actual (p : Slot) : Int :=
  if p.item.fee then max ((p.t:Int)-p.item.level) 0 else min p.t p.item.level
def linear (p : Slot) : Int :=
  if p.item.fee then (if p.on then (p.t:Int)-p.item.level else 0)
  else min p.t p.item.level

/-- Lower penalties serve larger levels in an ordered solution.
Zero is active, heights are in [1,H+1], and H+2 is inactive. -/
def penalty (H : Nat) (p : Slot) : Nat :=
  if p.item.fee then (if p.on then 0 else H+2) else H+1-p.item.level

def feeCost (p : Slot) : Nat := if p.item.fee ∧ p.on then p.item.level else 0
def energy (H : Nat) (p : Slot) := feeCost p + p.t * penalty H p

def mismatch (p q : Slot) :=
  p.item.fee = true ∧ q.item.fee = true ∧ p.on = true ∧ q.on = false ∧
  q.item.level < p.item.level

def inversion (H : Nat) (p q : Slot) := p.t < q.t ∧ penalty H p < penalty H q
def fits (H : Nat) (r : List Slot) := ∀ b ∈ r.map Slot.item, b.level ≤ H
def ordered (H : Nat) (r : List Slot) :=
  ∀ p ∈ r, ∀ q ∈ r, ¬(mismatch p q ∨ inversion H p q)
def gain (f : Slot → Int) (r : List Slot) := (r.map f).sum
def value (H : Nat) (r : List Slot) := (r.map (energy H)).sum

private theorem select (p : Slot) : linear (initial p) = actual p ∧ linear p ≤ actual p := by
  simp only [linear, initial, actual, decide_eq_true_eq]
  repeat' first | omega | split

private theorem products (a b x y : Nat) (h : a < b) (k : x < y) :
    a*y + b*x < a*x + b*y := by
  obtain ⟨r,e,hr⟩ : ∃ r : Nat, b=a+r ∧ 0<r := ⟨b-a,by omega,by omega⟩
  subst b
  simp only [Nat.add_mul]
  have l := Nat.mul_lt_mul_of_pos_left k hr
  omega

private theorem fixFee (H : Nat) (p q : Slot) (h : mismatch p q) :
    let r : Slot := ⟨p.t,q.item,p.on⟩
    let s : Slot := ⟨q.t,p.item,q.on⟩
    linear p + linear q ≤ linear r + linear s ∧
    energy H r + energy H s < energy H p + energy H q := by
  obtain ⟨a,b,c,d,e⟩ := h
  simp [linear,energy,feeCost,penalty,a,b,c,d]
  omega

private theorem fixOrder (H : Nat) (p q : Slot) (h : inversion H p q)
    (hp : p.item.level ≤ H) (hq : q.item.level ≤ H) :
    let r : Slot := ⟨p.t,q.item,q.on⟩
    let s : Slot := ⟨q.t,p.item,p.on⟩
    linear p + linear q ≤ linear r + linear s ∧
    energy H r + energy H s < energy H p + energy H q := by
  have smaller := products _ _ _ _ h.1 h.2
  constructor
  · have h1 := h.1
    have h2 := h.2
    unfold penalty at h2
    simp only [linear]
    cases fp : p.item.fee <;> cases fq : q.item.fee <;>
      cases ap : p.on <;> cases aq : q.on <;> simp [fp,fq,ap,aq] at h2 ⊢ <;> omega
  · change feeCost q + p.t * penalty H q + (feeCost p + q.t * penalty H p) <
           feeCost p + p.t * penalty H p + (feeCost q + q.t * penalty H q)
    omega

private theorem perm_gain {r s : List Slot} (f : Slot → Int) (p : r.Perm s) :
    gain f r = gain f s := by
  unfold gain
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

private theorem perm_value (H : Nat) {r s : List Slot} (p : r.Perm s) :
    value H r = value H s := by
  unfold value
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

private theorem step (H : Nat) (r : List Slot) (ok : fits H r) (bad : ¬ordered H r) :
    ∃ s : List Slot, (s.map Slot.t).Perm (r.map Slot.t) ∧
    (s.map Slot.item).Perm (r.map Slot.item) ∧ gain linear r ≤ gain linear s ∧
    value H s < value H r := by
  simp only [ordered, Classical.not_forall, Classical.not_not] at bad
  obtain ⟨p,hp,q,hq,hbad⟩ := bad
  have ne : q ≠ p := by
    intro e; subst q
    unfold mismatch inversion at hbad
    simp at hbad
  have first := List.perm_cons_erase hp
  have second := List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr hq : q ∈ r.erase p)
  let rest := (r.erase p).erase q
  have perm : r.Perm (p :: q :: rest) := first.trans (second.cons _)
  have build (a b : Bool)
      (h : linear p + linear q ≤ linear ⟨p.t,q.item,a⟩ + linear ⟨q.t,p.item,b⟩ ∧
       energy H ⟨p.t,q.item,a⟩ + energy H ⟨q.t,p.item,b⟩ < energy H p + energy H q) :
      ∃ s : List Slot, (s.map Slot.t).Perm (r.map Slot.t) ∧
        (s.map Slot.item).Perm (r.map Slot.item) ∧ gain linear r ≤ gain linear s ∧
        value H s < value H r := by
    refine ⟨⟨p.t,q.item,a⟩ :: ⟨q.t,p.item,b⟩ :: rest,
       (perm.map Slot.t).symm, List.Perm.trans (List.Perm.swap _ _ _) (perm.map Slot.item).symm, ?_⟩
    rw [perm_gain linear perm, perm_value H perm]
    simp only [gain, value, List.map_cons, List.sum_cons]
    omega
  cases hbad with
  | inl fee => exact build _ _ (fixFee H p q fee)
  | inr inv => exact build _ _ (fixOrder H p q inv
      (ok _ (List.mem_map_of_mem hp)) (ok _ (List.mem_map_of_mem hq)))

private theorem improve (H : Nat) (r : List Slot) (ok : fits H r) :
    ∃ s : List Slot, (s.map Slot.t).Perm (r.map Slot.t) ∧
    (s.map Slot.item).Perm (r.map Slot.item) ∧ ordered H s ∧ gain linear r ≤ gain linear s := by
  classical
  by_cases h : ordered H r
  · exact ⟨r,.rfl,.rfl,h,Int.le_refl _⟩
  obtain ⟨s,x,y,g,lt⟩ := step H r ok h
  have h' : fits H s := fun a ha ↦ ok a (y.mem_iff.mp ha)
  obtain ⟨t,i,j,k,l⟩ := improve H s h'
  exact ⟨t,i.trans x,j.trans y,k,Int.le_trans g l⟩
termination_by value H r

private theorem initialValues (r : List Slot) :
    (r.map initial).map Slot.t = r.map Slot.t ∧
    (r.map initial).map Slot.item = r.map Slot.item ∧
    gain linear (r.map initial) = gain actual r ∧
    gain linear r ≤ gain actual r := by
  induction r with
  | nil => simp [gain]
  | cons p r ih =>
    have h := select p
    simp only [gain,List.map_cons,List.sum_cons] at ih ⊢
    exact ⟨congrArg (List.cons p.t) ih.1,congrArg (List.cons p.item) ih.2.1,
      (by rw [h.1, ih.2.2.1]),Int.add_le_add h.2 ih.2.2.2⟩

/-- Any residual assignment admits a no-worse single-split assignment.
The upper statement is not conditional on a choice of activation count. -/
theorem singleSplit (H : Nat) (r : List Slot) (ok : fits H r) :
    ∃ s : List Slot, (s.map Slot.t).Perm (r.map Slot.t) ∧
    (s.map Slot.item).Perm (r.map Slot.item) ∧ ordered H s ∧
    gain actual r ≤ gain linear s ∧ gain linear s ≤ gain actual s := by
  obtain ⟨a,b,c,_⟩ := initialValues r
  have h : fits H (r.map initial) := by unfold fits; rw [b]; exact ok
  obtain ⟨s,x,y,z,g⟩ := improve H (r.map initial) h
  rw [a] at x
  rw [b] at y
  rw [c] at g
  exact ⟨s,x,y,z,g,(initialValues s).2.2.2⟩

/-- The penalty order really places active fees, heights (in decreasing
    order of their height) and inactive fees in consecutive blocks, up to
    ties of the row level. Active fees are the smallest fees. -/
theorem blocks (H : Nat) (r : List Slot) (bounded : fits H r) (o : ordered H r)
    (p q : Slot) (hp : p ∈ r) (hq : q ∈ r) :
    (p.item.fee = true → p.on = true → q.item.fee = true → q.on = false →
       p.item.level ≤ q.item.level ∧ q.t ≤ p.t) ∧
    (p.item.fee = true → p.on = true → q.item.fee = false → q.t ≤ p.t) ∧
    (p.item.fee = false → q.item.fee = true → q.on = false → q.t ≤ p.t) ∧
    (p.item.fee = false → q.item.fee = false → q.item.level < p.item.level →
       q.t ≤ p.t) := by
  have bad := o p hp q hq
  have a := bounded p.item (List.mem_map_of_mem hp)
  have b := bounded q.item (List.mem_map_of_mem hq)
  unfold mismatch inversion penalty at bad
  refine ⟨?_,?_,?_,?_⟩
  · intro u v w z; simp [u,v,w,z] at bad; omega
  · intro u v w; simp [u,v,w] at bad; omega
  · intro u v w; simp [u,v,w] at bad; omega
  · intro u v w; simp [u,v] at bad; omega

/-- For a unit layer, the two entries are the numbers of control levels
and heights above it. Repeating a row represents multiple unit layers. -/
abbrev Layers := List (Nat × Nat)

def covered (u : Layers) (i : Nat) : Int :=
  (u.map (fun z ↦ (min z.1 (z.2+i) : Nat))).sum

def count (u : Layers) (i : Nat) : Int :=
  (u.map (fun z ↦ if z.2+i < z.1 then (1:Int) else 0)).sum

def firstSum (b : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => firstSum b i + b i

def chosen (e : Nat → Int) : Nat → Nat
  | 0 => 0
  | i+1 => chosen e i + (if 0 < e i then 1 else 0)

def objective (u : Layers) (b : Nat → Int) (i : Nat) :=
  covered u i - firstSum b i

def marginal (u : Layers) (b : Nat → Int) (i : Nat) := count u i - b i

theorem increment (u : Layers) (b : Nat → Int) (i : Nat) :
    objective u b (i+1) - objective u b i = marginal u b i := by
  have diff : covered u (i+1) - covered u i = count u i := by
    induction u with
    | nil => simp [covered,count]
    | cons z tail ih =>
      simp only [covered, count, List.map_cons, List.sum_cons, Int.natCast_add] at ih ⊢
      split <;> omega
  unfold objective marginal
  rw [firstSum]
  omega

private theorem decreasing (u : Layers) (b : Nat → Int)
    (sorted : ∀ i j, i ≤ j → b i ≤ b j) :
    ∀ i j, i ≤ j → marginal u b j ≤ marginal u b i := by
  intro i j h
  have mon : count u j ≤ count u i := by
    induction u with
    | nil => simp [count]
    | cons z tail ih =>
      simp only [count, List.map_cons, List.sum_cons] at ih ⊢
      repeat' first | omega | split
  have l := sorted i j h
  unfold marginal
  omega

private theorem allChosen (e : Nat → Int) (n : Nat) (pos : ∀ i, i < n → 0 < e i) :
    chosen e n = n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [chosen, ite_eq_left (pos i (by omega)), ih (fun k m ↦ pos k (by omega))]

/-- k is the number of strictly positive increments among the first R fees.
It maximizes the layer objective, including when some increments are zero.
The fee list is represented by a monotone sequence truncated at R. -/
theorem optimalCount (u : Layers) (b : Nat → Int) (R : Nat)
    (sorted : ∀ i j, i ≤ j → b i ≤ b j) :
    let k := chosen (marginal u b) R
    k ≤ R ∧ (∀ j, j ≤ R → objective u b j ≤ objective u b k) ∧
      objective u b k = covered u 0 + firstSum (fun i ↦ max (marginal u b i) 0) R := by
  induction R with
  | zero =>
    change 0 ≤ 0 ∧ (∀ j : Nat, j ≤ 0 → objective u b j ≤ objective u b 0) ∧ _
    simp [objective,firstSum,chosen]
  | succ n ih =>
    dsimp only at ih ⊢
    obtain ⟨bound,dominates,identity⟩ := ih
    have inc := increment u b n
    rw [chosen, firstSum]
    by_cases take : 0 < marginal u b n
    · have prev := allChosen (marginal u b) n (fun i h ↦
        Int.lt_of_lt_of_le take (decreasing u b sorted i n (by omega)))
      rw [prev] at identity dominates
      rw [prev,ite_eq_left take]
      refine ⟨by omega,?_,by omega⟩
      intro j hj
      by_cases last : j = n+1
      · subst j; exact Int.le_refl _
      have p := dominates j (by omega)
      omega
    · rw [ite_eq_right take, Nat.add_zero]
      refine ⟨by omega,?_,by omega⟩
      intro j hj
      by_cases last : j = n+1
      · have p := dominates n (Nat.le_refl n)
        subst j
        omega
      exact dominates j (by omega)

end Split
