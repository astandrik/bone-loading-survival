import Reference
open Reference

example (k : Nat) (p : List Slot) (ok : valid p)
    (px : (p.map Slot.x).Perm (copies (planF13.map Slot.x) k))
    (py : (p.map Slot.y).Perm (copies (planF13.map Slot.y) k)) :
    (k:Int)*173 - 14*(p.map (fun e ↦ if e.s = 10 then (0:Int) else 1)).sum ≤
    (p.map (fun e ↦ 2 * (if e.s < e.x ∧ e.s < e.y then gap e else 0) - gap e)).sum :=
  female k p ⟨px,py⟩ ok

example (k : Nat) (p : List Slot) (ok : valid p)
    (px : (p.map Slot.x).Perm (copies (planM17.map Slot.x) k))
    (py : (p.map Slot.y).Perm (copies (planM17.map Slot.y) k)) :
    (k:Int)*170 - 10*(p.map (fun e ↦ if e.s = 10 then (0:Int) else 1)).sum ≤
    (p.map (fun e ↦ if e.s < e.x ∧ e.s < e.y then gap e else 0)).sum :=
  male k p ⟨px,py⟩ ok

#print axioms Reference.femalePrice
#print axioms Reference.malePrice
#print axioms Reference.female
#print axioms Reference.male
#print axioms Reference.required
#print axioms Reference.plans
