import N18.Radial.ChartFirstTarget

namespace N18.Radial.Fast.PriceRows.Tiers

open Refine

variable {n : Nat}

def previous (i : Fin n) : Fin n := ⟨i.val - 1, by omega⟩

/-- Adjacent tiers share one cumulative price vector. -/
def average (D : Sheet n) (f : (Axis → Int) → Axis → Int) :=
  let left := D.accumulate false
  let right := D.accumulate true
  let values := Sheet.tabulate fun k => f (right.atKey k)
  Sheet.tabulate fun k i =>
    let last := if k.val = 0 then f (left.atKey k) i else values.atKey (previous k) i
    up (values.atKey k i + last) 2

def subtotal (k u : Axis → Int) (front : Bool) :=
  Fin.foldl 22 (fun v j =>
    if decide (j.val < 9) == front then
      v + fold6 (fun s => k (j,s) * u (j,s))
    else v) 0

def price (M : Market) (z : Sheet 1) (u : Axis → Int) (i : Axis) :=
  let k := M.key i
  min (up (subtotal k u true) scale57) (z.atKey 0 i) + up (subtotal k u false) scale57

def actual (M : Market) (D : Totals n) (q : Nat) :=
  let z := M.levels (up (q*scale57) 1000000 + D.spare) D.zero
  average D.booked (price M z)

/-- The polar multiplier search uses one fixed order per axis. -/
def polar (w k u : Axis → Int) (β : Int) (v : List (Int × Axis)) :=
  let a := max 0 (Cap.crossing w u v β)
  up (a*β) scale57 +
  up (Market.sumRow fun j =>
    max 0 (k j - (a*w j)/2199023255552) * max 0 (u j)) scale57

def prices (B : Book n) (R : Reserve) (M : Market) (W : Sheet 1) (q : Nat) :=
  let β := up (q*scale57) 1000000 + R.spare
  let w := W.atKey 0
  let orders := cache fun i : Fin 132 => Cap.order w (M.key (axisAt i.val))
  average B.table fun u i => polar w (M.key i) u β (orders.get ⟨number i,number_lt i⟩)

end N18.Radial.Fast.PriceRows.Tiers
