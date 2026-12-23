import N18.Radial.ChartMidBazaar

namespace N18.Radial.Fast.Refine.Latitude.Barter

abbrev Strip := Array (Int × Fin 132)
abbrev Rates := Cache 132 (Strip × Strip)

def offset (p : Int × Axis) : Int × Fin 132 := (p.1,⟨number p.2,number_lt p.2⟩)

def compact (xs : Bazaar.Strip) : Strip := (xs.map offset).toArray

@[noinline] def prepare (M : Market) : Rates :=
  cache fun k =>
    let p := Bazaar.row (M.table.atKey k)
    (compact p.1,compact p.2)

variable {n : Nat}

def dot (v : @& Sheet n) (k : Fin n) (xs : @& Strip) :=
  let start := k.val * 132
  xs.foldl (fun t x =>
    let y := v.data[start + x.2.val]'(by rw [v.size]; unfold start; omega)
    if y = 0 then t else t + x.1 * y) (0 : Int)

def price (t : @& Rates) (z : @& Sheet 1) (D : @& Sheet n) (k : Fin n) (i : Axis) :=
  let p := t.get ⟨number i,number_lt i⟩
  min (up (dot D k p.1) scale57) (z.atKey 0 i) + up (dot D k p.2) scale57

def charge (t : Rates) (z D : Sheet 1) := Sheet.tabulate (n:=1) fun _ => price t z D 0

def earlier (z : Sheet 1) (P : Sheet n) (k : Fin n) (i : Axis) :=
  if h : 0 < k.val then P.atKey ⟨k.val-1,by omega⟩ i else min 0 (z.atKey 0 i)

def actual (t : Rates) (M : Market) (D : Totals n) (q : Nat) : Sheet n :=
  let z := M.levels (up (q*scale57) 1000000 + D.spare) D.zero
  let R := D.booked.accumulate true
  let P := Sheet.tabulate (price t z R)
  Sheet.tabulate fun k i => up (P.atKey k i + earlier z P k i) 2

end N18.Radial.Fast.Refine.Latitude.Barter
