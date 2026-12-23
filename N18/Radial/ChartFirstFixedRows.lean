import N18.Radial.ChartFirstJetLibrary

namespace N18.Radial.Fast.FixedRows

def interpolate (a b : Int) (n j : Nat) :=
  if n = 0 then a else ((n-(j:Int))*a+j*b)/n

def pad (a : Int) : Raw := ⟨(a-6)/65536,up (a+6) 65536⟩

def levels (a : Int) :=
  let p := FixedAngle.corners a
  let s := pad p.1
  let c := pad p.2
  (Raw.mk (max s.lo 0) (min s.hi Word.unit),Raw.mk (max c.lo (-Word.unit)) (min c.hi Word.unit))

def mul (x y : Raw) :=
  let a := x.lo * y.lo
  let b := x.lo * y.hi
  let c := x.hi * y.lo
  let d := x.hi * y.hi
  Raw.mk (min (min a b) (min c d) / Word.unit) (up (max (max a b) (max c d)) Word.unit)

def sub (x y : Raw) := x.plus ⟨-y.hi,-y.lo⟩

def inv (x : Raw) :=
  Raw.mk (Word.unit * Word.unit / x.hi) (up (Word.unit * Word.unit) x.lo)

def times (n : Int) (x : Raw) := Raw.mk (min (n*x.lo) (n*x.hi)) (max (n*x.lo) (n*x.hi))

def nominal (x : Raw) :=
  let y := (times 200 x).divBy 19
  (times 400 ⟨min Word.unit y.lo,min Word.unit y.hi⟩).divBy 381

def area (z l d : Raw) (n j : Nat) :=
  let c := (mul d l).divBy 2
  let e := (mul (mul z d) d).divBy 6
  (if 0 < j then c.plus e else Raw.mk 0 0).plus (if j < n then sub c e else Raw.mk 0 0)

structure Edge where
  i : Fin 22
  j : Fin 22
  x : Raw
  w : Raw

structure Data where
  n : Nat
  a : Int
  b : Int
  d : Raw
  cuts : Four Edge

def strip (b : Edge) (d x : Raw) (g : Pair) :=
  let u := mul (sub x b.x) b.w
  let v := min Word.unit (x.hi+d.hi)
  let e := (mul (mul (mul ⟨v,v⟩ d) d) b.w).divBy 8
  Strip.mk b.i b.j (Word.unit - max u.lo 0) (min u.hi Word.unit + e.hi)
    (if g = (true,true) then (nominal x).toWord else Word.zero)

def latitude (w : Data) (j : Nat) :=
  let z := levels (interpolate w.a w.b w.n j)
  Latitude.mk z.1.toWord z.2.toWord (area z.1 z.2 w.d w.n j).hi
    (save4 fun g => strip (at4 w.cuts g) w.d z.1 g)

def setup {r : Fin 13 → Nat} {c : Nat} (g : Guide) (h : Cache 13 Data)
    (y : Fin c → Direction) : Board r c :=
  PriceRows.Layout.setup g (fun i j => latitude (h.get i) j.val) y

end N18.Radial.Fast.FixedRows
