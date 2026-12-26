import Budget
open Budget

example (w h v lam : Int) (e : Pair)
    (hh : 0 ≤ h) (hw : h ≤ w) (hv : 2*v ≤ w) (hl : h ≤ lam)
    (hs : 0 ≤ e.s) (hu : e.s ≤ h) :
    let d := min w (max (e.y-e.s) 0) - min w (max (e.x-e.s) 0)
    credit w v e.y - charge w h v lam e.x - lam * (if e.s = 0 then 0 else 1)
      ≤ if e.s < e.x ∧ e.s < e.y then d else -d :=
  price w h v lam e hh hw hv hl hs hu

example (k : Nat) (rows : List Pair)
    (px : (rows.map Pair.x).Perm (copies control k))
    (py : (rows.map Pair.y).Perm (copies loaded k))
    (ok : ∀ e ∈ rows, 0 ≤ e.s ∧ e.s ≤ 24)
    (fail : (rows.map (cost 170)).sum ≤ 0) :
    44 * (60 * (k:Int)) ≤ 1365 * (rows.map (fun e ↦ if e.s = 0 then (0:Int) else 1)).sum :=
  necessary k rows px py ok fail

#print axioms Budget.price
#print axioms Budget.aggregate
#print axioms Budget.bounds
#print axioms Budget.necessary
