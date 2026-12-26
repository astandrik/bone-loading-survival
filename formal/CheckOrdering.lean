import Ordering
open Ordering

/- Verify the conclusion in expanded form. Neither a cut nor a score function
   is chosen before the improved list. No constraints on the input order. -/
example (r : List Pair) :
    ∃ s : List Pair,
    (s.map Pair.x).Perm (r.map Pair.x) ∧ (s.map Pair.y).Perm (r.map Pair.y) ∧
    (∀ p ∈ s, ∀ q ∈ s, p.x < q.x →
      (p.x < p.y → q.x < q.y → q.y ≤ p.y) ∧
      (p.y ≤ p.x → q.y ≤ q.x → p.y ≤ q.y)) ∧
    ∀ a : Nat, ∀ g : Nat → Int, (∀ i j, i ≤ j → g i ≤ g j) →
      (s.map (fun p ↦ if a < p.x ∧ a < p.y then g p.y - g p.x else 0)).sum ≤
      (r.map (fun p ↦ if a < p.x ∧ a < p.y then g p.y - g p.x else 0)).sum := by
  obtain ⟨s,px,py,order,ans⟩ := simultaneous r
  refine ⟨s,px,py,?_,ans⟩
  intro p hp q hq h
  have v := order p hp q hq
  unfold conflict at v
  omega

#print axioms Ordering.exchange
#print axioms Ordering.simultaneous
#print axioms Ordering.positiveLayer
