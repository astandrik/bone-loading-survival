import Landmark

open Landmark

/- Tie convention and arbitrary nonnegative integer prices are part of the contract. -/
example (p q x y h : Int) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 ≤ h) :
    let C := if y = 0 then p * max (x - h) 0
      else if x ≤ h then min (q * (y - x)) (p * (x - y)) else q * (y - x)
    let G := fun s : Int ↦
      let d := max (y-s) 0 - max (x-s) 0
      if s < x ∧ s < y then q * d else p * (-d)
    (∀ s : Int, 0 ≤ s → s ≤ h → C ≤ G s) ∧
      (∃ s : Int, 0 ≤ s ∧ s ≤ h ∧ G s = C) :=
  leastCost p q x y h hp hq hx hy hh

example (p q h v w : Int) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (rows : List Row) (ok : ∀ e ∈ rows, feasible p q h v w e) :
    (rows.map (fun e ↦ e.a + e.b)).sum ≤
      (rows.map (fun e ↦ score p q e.x e.y e.shift)).sum :=
  aggregate p q h v w hp hq rows ok

#print axioms Landmark.lower
#print axioms Landmark.attain
#print axioms Landmark.leastCost
#print axioms Landmark.price
#print axioms Landmark.aggregate
#print axioms Landmark.denom
