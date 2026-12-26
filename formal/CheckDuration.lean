import Duration
open Duration

/- Read the main female certificate without the packaged conclusion.
   Tie flags are unpacked in a separate general contract below. -/
example :
    pFWhole.length = 60 ∧ pFWhole.all (valid .whole 170 24) = true ∧
    (pFWhole.map (joint 170)).sum = 618 ∧ (pFWhole.map (single 170)).sum = 1007 ∧
    ∀ q : List Slot, (q.map Slot.x).Perm (pFWhole.map Slot.x) →
      (q.map Slot.y).Perm (pFWhole.map Slot.y) → q.all (valid .whole 170 24) = true →
      618 ≤ (q.map (joint 170)).sum ∧ (q.map (single 170)).sum ≤ 1007 :=
  boundFWhole

example (s : Slot) :
    valid .whole 170 24 s = true ↔
    0 ≤ s.x ∧ s.x ≤ 194 ∧ 0 ≤ s.y ∧ s.y ≤ 194 ∧ 0 ≤ s.s ∧ s.s ≤ 24 ∧ s.left = false := by
  cases s with
  | mk x y t left => cases left <;> simp [valid] <;> omega

example (s : Slot) :
    valid .knots 170 24 s = true ↔
    0 ≤ s.x ∧ s.x ≤ 194 ∧ 0 ≤ s.y ∧ s.y ≤ 194 ∧ 0 ≤ s.s ∧ s.s ≤ 24 ∧
      (s.left = true → 0 < s.s) := by
  cases s with
  | mk x y t left => cases left <;> simp [valid] <;> omega

example (s : Slot) :
    valid .endpoints 170 24 s = true ↔
    0 ≤ s.x ∧ s.x ≤ 194 ∧ 0 ≤ s.y ∧ s.y ≤ 194 ∧
    (s.s = 0 ∨ s.s = 24) ∧ s.left = false := by
  cases s with
  | mk x y t left => cases left <;> simp [valid] <;> omega

example (p : Slot) : joint 170 p =
    if decide ((p.s < p.x ∧ p.s < p.y) ∨
               (p.left = true ∧ p.s ≤ p.x ∧ p.s ≤ p.y)) then
       min 170 (max (p.y-p.s) 0) - min 170 (max (p.x-p.s) 0) else 0 := rfl

example : exactExample .knots pFClosure 617 1007 := boundFClosure
example : exactExample .endpoints pFEnds 631 1007 := boundFEnds
example : exactExample .whole pMWhole (-169) 1473 := boundMWhole
example : exactExample .knots pMClosure (-169) 1473 := boundMClosure
example : exactExample .endpoints pMEnds (-169) 1473 := boundMEnds

#print axioms Duration.jointPrice
#print axioms Duration.singlePrice
#print axioms Duration.sumPrices
#print axioms Duration.boundFWhole
#print axioms Duration.boundFClosure
#print axioms Duration.boundFEnds
#print axioms Duration.boundMWhole
#print axioms Duration.boundMClosure
#print axioms Duration.boundMEnds
