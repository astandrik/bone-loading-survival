import Split
open Split

/-- An expanded statement of the order produced by the exchange proof. -/
example (H : Nat) (r : List Slot) (ok : ∀ b ∈ r.map Slot.item, b.level ≤ H) :
  ∃ s : List Slot,
    (s.map Slot.t).Perm (r.map Slot.t) ∧ (s.map Slot.item).Perm (r.map Slot.item) ∧
    (∀ p ∈ s, ∀ q ∈ s,
      (p.item.fee = true → p.on = true → q.item.fee = true → q.on = false →
        p.item.level ≤ q.item.level ∧ q.t ≤ p.t) ∧
      (p.item.fee = true → p.on = true → q.item.fee = false → q.t ≤ p.t) ∧
      (p.item.fee = false → q.item.fee = true → q.on = false → q.t ≤ p.t) ∧
      (p.item.fee = false → q.item.fee = false →
        q.item.level < p.item.level → q.t ≤ p.t)) ∧
    (r.map actual).sum ≤ (s.map linear).sum ∧ (s.map linear).sum ≤ (s.map actual).sum := by
  obtain ⟨s,x,y,o,h,g⟩ := singleSplit H r ok
  refine ⟨s,x,y,?_,h,g⟩
  intro p hp q hq
  exact blocks H s (fun i a ↦ ok i (y.mem_iff.mp a)) o p q hp hq

example (p : Slot) :
  actual p = (if p.item.fee then max ((p.t:Int)-p.item.level) 0
              else (min p.t p.item.level : Nat)) := by
  unfold actual
  split <;> omega

example (u : List (Nat × Nat)) (b : Nat → Int) (i : Nat) :
    (covered u (i+1) - firstSum b (i+1)) - (covered u i - firstSum b i) =
      (u.map (fun z ↦ if z.1 > z.2+i then (1:Int) else 0)).sum - b i :=
  increment u b i

example (u : List (Nat × Nat)) (b : Nat → Int) (R : Nat)
    (sorted : ∀ i j, i ≤ j → b i ≤ b j) :
    let k := chosen (fun i ↦ count u i - b i) R
    k ≤ R ∧ (∀ j, j ≤ R → covered u j - firstSum b j ≤ covered u k - firstSum b k) ∧
    covered u k - firstSum b k = covered u 0 + firstSum (fun i ↦ max (count u i - b i) 0) R :=
  optimalCount u b R sorted

#print axioms Split.singleSplit
#print axioms Split.blocks
#print axioms Split.increment
#print axioms Split.optimalCount
