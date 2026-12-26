module
public import Init

/-!
# One simultaneous improvement, for arbitrary finite samples

Coordinates are natural ranks. The score is any nondecreasing integer-valued
function on ranks. The permutation is chosen BEFORE the threshold and score.
The asymmetric inequalities allow a pair to cross the diagonal during a swap.
-/
public section
namespace Ordering

structure Pair where
  x : Nat
  y : Nat
  deriving DecidableEq

def conflict (p q : Pair) : Prop :=
  p.x < q.x ∧
  ((p.x < p.y ∧ q.x < q.y ∧ p.y < q.y) ∨
   (p.y ≤ p.x ∧ q.y ≤ q.x ∧ q.y < p.y))

def normal (rows : List Pair) : Prop :=
  ∀ p ∈ rows, ∀ q ∈ rows, ¬conflict p q

def cost (a : Nat) (g : Nat → Int) (p : Pair) :=
  if a < p.x ∧ a < p.y then g p.y - g p.x else 0

def total (a : Nat) (g : Nat → Int) (r : List Pair) := (r.map (cost a g)).sum

def improves (r s : List Pair) : Prop :=
  ∀ (a : Nat) (g : Nat → Int), (∀ i j, i ≤ j → g i ≤ g j) →
    total a g s ≤ total a g r

def crossed (p q : Pair) (r : List Pair) : List Pair :=
  ⟨p.x,q.y⟩ :: ⟨q.x,p.y⟩ :: r

theorem exchange (p q : Pair) (h : conflict p q) (r : List Pair) :
    improves (p :: q :: r) (crossed p q r) := by
  intro a g mon
  simp only [total, crossed, List.map_cons, List.sum_cons, cost]
  obtain ⟨hx, hpos | hneg⟩ := h
  · obtain ⟨hp,hq,hy⟩ := hpos
    have yord := mon _ _ (Nat.le_of_lt hy)
    have right := mon _ _ (Nat.le_of_lt hq)
    repeat' first | omega | split
  · obtain ⟨hp,hq,hy⟩ := hneg
    have xord := mon _ _ (Nat.le_of_lt hx)
    repeat' first | omega | split

/-- Add the control rank on every row. The resulting nonnegative potential
is equivalent, for fixed controls, to the identity-rank joint score. -/
def energy (a : Nat) (p : Pair) : Nat :=
  if a < p.x ∧ a < p.y then p.y else p.x

def weight (a : Nat) (r : List Pair) := (r.map (energy a)).sum
def potential (cuts : List Nat) (r : List Pair) := (cuts.map (fun a ↦ weight a r)).sum

private theorem perm_weight {r s : List Pair} (p : r.Perm s) (a : Nat) :
    weight a r = weight a s := by
  unfold weight
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

private theorem perm_cost {r s : List Pair} (p : r.Perm s) (a : Nat) (g : Nat → Int) :
    total a g r = total a g s := by
  unfold total
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

private theorem smaller {f g : Nat → Nat} (cuts : List Nat)
    (le : ∀ t, f t ≤ g t) (lt : ∃ t ∈ cuts, f t < g t) :
    (cuts.map f).sum < (cuts.map g).sum := by
  obtain ⟨t,ht,w⟩ := lt
  have weak (l : List Nat) : (l.map f).sum ≤ (l.map g).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (le i) ih
  induction cuts with
  | nil => simp at ht
  | cons i cuts ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ht with e | m
    · subst i; exact Nat.add_lt_add_of_lt_of_le w (weak cuts)
    · exact Nat.add_lt_add_of_le_of_lt (le i) (ih m)

def covers (cuts : List Nat) (r : List Pair) : Prop :=
  (∀ x ∈ r.map Pair.x, x ∈ cuts) ∧ (∀ y ∈ r.map Pair.y, y ∈ cuts)

private theorem step (r : List Pair) (h : ¬ normal r) (cuts : List Nat)
    (hc : covers cuts r) :
    ∃ s : List Pair, (s.map Pair.x).Perm (r.map Pair.x) ∧
      (s.map Pair.y).Perm (r.map Pair.y) ∧ improves r s ∧
      potential cuts s < potential cuts r := by
  simp only [normal, Classical.not_forall, Classical.not_not] at h
  obtain ⟨p,hp,q,hq,hbad⟩ := h
  have ne : q ≠ p := by
    intro e; subst q; exact Nat.lt_irrefl _ hbad.1
  have first := List.perm_cons_erase hp
  have second := List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr hq : q ∈ r.erase p)
  let rest := (r.erase p).erase q
  have perm : r.Perm (p :: q :: rest) := first.trans (second.cons _)
  refine ⟨crossed p q rest, ?_, ?_, ?_, ?_⟩
  · exact (perm.map Pair.x).symm
  · exact List.Perm.trans (List.Perm.swap _ _ _) (perm.map Pair.y).symm
  · intro a g hg
    rw [perm_cost perm]
    exact exchange p q hbad rest a g hg
  · apply smaller cuts
    · intro a
      change weight a (crossed p q rest) ≤ weight a r
      rw [perm_weight perm]
      simp only [weight, crossed, List.map_cons, List.sum_cons, energy]
      unfold conflict at hbad
      repeat' first | omega | split
    · obtain ⟨hx, hpos | hneg⟩ := hbad
      · refine ⟨p.x, hc.1 _ (List.mem_map_of_mem hp), ?_⟩
        change weight p.x (crossed p q rest) < weight p.x r
        rw [perm_weight perm]
        simp only [weight, crossed, List.map_cons, List.sum_cons, energy]
        repeat' first | omega | split
      · refine ⟨q.y, hc.2 _ (List.mem_map_of_mem hq), ?_⟩
        change weight q.y (crossed p q rest) < weight q.y r
        rw [perm_weight perm]
        simp only [weight, crossed, List.map_cons, List.sum_cons, energy]
        repeat' first | omega | split

def conclusion (r : List Pair) : Prop :=
  ∃ s : List Pair, (s.map Pair.x).Perm (r.map Pair.x) ∧
    (s.map Pair.y).Perm (r.map Pair.y) ∧ normal s ∧ improves r s

private theorem descend (cuts : List Nat) (r : List Pair) (hc : covers cuts r) :
    conclusion r := by
  classical
  by_cases h : normal r
  · exact ⟨r, .rfl, .rfl, h, fun _ _ _ ↦ Int.le_refl _⟩
  obtain ⟨s,hx,hy,d,lt⟩ := step r h cuts hc
  have cs : covers cuts s :=
    ⟨fun x m ↦ hc.1 x (hx.mem_iff.mp m), fun y m ↦ hc.2 y (hy.mem_iff.mp m)⟩
  obtain ⟨u,ux,uy,ok,better⟩ := descend cuts s cs
  exact ⟨u, ux.trans hx, uy.trans hy, ok,
    fun a g hg ↦ Int.le_trans (better a g hg) (d a g hg)⟩
termination_by potential cuts r

/-- Full finite ordering statement. Neither the window nor the monotone
function is an input to the improved pairing. -/
theorem simultaneous (r : List Pair) :
    ∃ s : List Pair, (s.map Pair.x).Perm (r.map Pair.x) ∧
      (s.map Pair.y).Perm (r.map Pair.y) ∧ normal s ∧
      ∀ a g, (∀ i j, i ≤ j → g i ≤ g j) → total a g s ≤ total a g r := by
  apply descend (r.map Pair.x ++ r.map Pair.y) r
  exact ⟨fun _ h ↦ List.mem_append_left _ h, fun _ h ↦ List.mem_append_right _ h⟩

/-- Numerical inequality for the first pass of the independent quantile proof.
Here a and b are the marginals on the larger and the smaller upper set for
the first coordinate, and c and d those for the second coordinate. -/
theorem positiveLayer (m a b c d old : Int)
    (pos : 0 ≤ old) (mass : a+d-b-c ≤ old) :
    max (a+d-m) 0 - max (b+c-m) 0 ≤ old := by omega

end Ordering
