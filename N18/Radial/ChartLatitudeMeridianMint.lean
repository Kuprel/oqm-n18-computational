import N18.Radial.ChartMidMeridianTally

namespace N18.Radial.TinyNative.Delta.Meridian.Mint

def unit : Int := 1000000000000000

def slots (f : Slot → Int) :=
  (f (true,0) + (f (true,1) + f (true,2))) +
  (f (false,0) + (f (false,1) + f (false,2)))

def addUp (f : Axis → Int) :=
  ((List.finRange 22).map fun i => slots fun j => f (i,j)).sum

def fees (t : Vec) (b : Bool) := fun j : Axis => Delta.tariff t b j.1

def allNumbers (t : Vec) (U : Cells) :=
  Current.numbers U [] ++ Current.axes.map (fees t true) ++ Current.axes.map (fees t false)

structure Sheet where
  d : Nat
  a : Current.Grid
  low : Index Int
  high : Index Int

def Sheet.rate (s : Sheet) (b : Bool) := if b then s.high else s.low

@[noinline] def prepare (t : Vec) (U : Cells) : Sheet :=
  let d := Current.common (allNumbers t U)
  let create := fun b => tabulate fun j => Current.put d (fees t b j)
  ⟨d, Current.grid d U, create false, create true⟩

structure Lot where
  n : Nat
  v : Index Int

@[noinline] def funds (m : Axis → Rat) : Lot :=
  let n := Current.common (Current.axes.map m)
  ⟨n,tabulate fun i => Current.put n (m i)⟩

@[inline] def debit (a t m : Index Int) (x : Int) (j : Axis) :=
  let y := m.get j
  if y = 0 then 0 else max 0 (a.get j * unit - x * t.get j) * y

@[noinline] def charge (s : Sheet) (z : Lot) (i : Axis) (b : Bool) (l : Int) :=
  let x := max 0 l
  let q := addUp (debit (s.a.get i) (s.rate b) z.v x)
  (x:Rat) / unit * quota b + (q:Rat) / ((s.d:Rat)*unit*z.n)

structure Board where
  base : Sheet
  plan : Index (List (Int × Axis) × List (Int × Axis))

def arrange (a t : Index Int) :=
  let qs := Current.axes.filterMap fun j =>
    let v := t.get j
    if v ≤ 0 then none else some ((a.get j * unit) / v,j)
  qs.mergeSort (fun u v => u.1 ≥ v.1)

@[noinline] def board (t : Vec) (U : Cells) : Board :=
  let s := prepare t U
  ⟨s,tabulate fun i => (arrange (s.a.get i) s.low, arrange (s.a.get i) s.high)⟩

def pick (m t : Index Int) : List (Int × Axis) → Int → Int
  | [],_ => 0
  | x::xs,q =>
    let v := t.get x.2 * m.get x.2 * 2000
    if q ≤ v then x.1 else pick m t xs (q-v)

def price (s : Board) (m : Lot) (i : Axis) (b : Bool) :=
  let p := s.plan.get i
  let k := if b then p.2 else p.1
  let q : Int := (if b then 27 else 99) * s.base.d * m.n
  charge s.base m i b (pick m.v (s.base.rate b) k q)

def under (s : Sheet) (m : Lot) (b : Bool) :=
  let v := addUp fun j => (s.rate b).get j * m.v.get j
  decide (v * 2000 < (if b then 27 else 99) * s.d * m.n)

@[noinline] def quote (s : Board) (m : Axis → Rat) :=
  let z := funds m
  if under s.base z false && under s.base z true then
    tabulate fun i => charge s.base z i false 0
  else tabulate fun i => min (price s z i false) (price s z i true)

end N18.Radial.TinyNative.Delta.Meridian.Mint
