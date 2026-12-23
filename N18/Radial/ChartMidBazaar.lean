import N18.Radial.ChartMidAuction

namespace N18.Radial.Fast.Refine.Latitude.Bazaar

abbrev Strip := List (Int × Axis)
abbrev Row := Strip × Strip
abbrev Costs := Cache 132 Row

def add (k : Axis → Int) (j : Fin 22) (s : Slot) (xs : Strip) :=
  let v := k (j,s)
  if v = 0 then xs else (v,j,s) :: xs

def stripe (k : Axis → Int) (j : Fin 22) (xs : Strip) :=
  order.foldr (add k j) xs

def extend (k : Axis → Int) (p : Row) (j : Fin 22) : Row :=
  if j.val < 9 then (stripe k j p.1,p.2)
  else (p.1,stripe k j p.2)

def row (k : Axis → Int) : Row := Fin.foldl 22 (extend k) ([],[])

@[noinline] def prepare (M : Market) : Costs :=
  cache fun i => row (M.table.atKey i)

def dot (u : Axis → Int) (xs : Strip) :=
  xs.foldl (fun s p => s + p.1 * u p.2) (0 : Int)

def fee (t : Costs) (z : Sheet 1) (u : Axis → Int) (i : Axis) :=
  let p := t.get ⟨number i,number_lt i⟩
  min (up (dot u p.1) scale57) (z.atKey 0 i) + up (dot u p.2) scale57

def charge (t : Costs) (z D : Sheet 1) := Sheet.tabulate (n:=1) fun _ => fee t z (D.atKey 0)

variable {n : Nat}

def left (t : Costs) (z : Sheet 1) (L P : Sheet n) (k : Fin n) :=
  if h : 0 < k.val then P.atKey ⟨k.val-1,by omega⟩ else fee t z (L.atKey k)

def actual (t : Costs) (M : Market) (D : Totals n) (q : Nat) : Sheet n :=
  let z := M.levels (up (q*scale57) 1000000 + D.spare) D.zero
  let L := D.booked.accumulate false
  let R := D.booked.accumulate true
  let P := Sheet.tabulate fun k => fee t z (R.atKey k)
  Sheet.tabulate fun k i => up (P.atKey k i + left t z L P k i) 2

end N18.Radial.Fast.Refine.Latitude.Bazaar
