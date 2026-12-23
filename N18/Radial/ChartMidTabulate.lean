import N18.Radial.ChartMidPairSum

namespace N18.Radial.MidCalc
open N18.Radial.Fast


abbrev Knots (n : Nat) (T : Type) := Cache n (Two T)
abbrev Grid (n : Nat) (T : Type) := Knots n (Knots n T)

variable {n : Nat} {T : Type}

@[noinline] def knots (f : Fin n → Bool → T) : Knots n T :=
  cache fun i => save2 (f i)

@[inline] def knot (k : Knots n T) (i : Fin n) (b : Bool) := (k.get i).get b

@[noinline] def grid (f : Fin n → Bool → Fin n → Bool → T) : Grid n T :=
  knots fun i b => knots (f i b)

@[inline] def cell (t : Grid n T) (i : Fin n) (s : Bool) (j : Fin n) (b : Bool) :=
  knot (knot t i s) j b

structure SamplePoint where
  lat : Circle
  lon : Tones
  a : Channels
  b : Channels

def atAngles (a b : Axis) (x y : Circle) : SamplePoint :=
  let t := product x.cos y.cos
  ⟨x,tones y.cos,a.atPoint x.sin t,b.atPoint x.sin t⟩

def tabulate (a b : Axis) (x y : Knots n Circle) : Grid n SamplePoint :=
  grid fun i s j r => atAngles a b (knot x i s) (knot y j r)

structure Role where
  range : Interval
  straight : Bool
  positive : Bool
  takeA : Bool
  takeB : Bool

def Role.entry (r : Role) (p : SamplePoint) : Specimen :=
  ⟨r.range.fraction p.lat.sin,p.lon,combineBoth r.straight r.positive r.takeA r.takeB p.a p.b⟩

abbrev Packed := Int × Cache 9 Int

def Role.pack (r : Role) (t : Grid n SamplePoint) : Grid n Packed :=
  grid fun i s j b =>
    let e := cell t i s j b
    (e.lat.cos,(r.entry e).save)

@[inline] def gramEntry (q : Packed) (i j : Fin 9) :=
  product (product (q.2.get i) (q.2.get j)) q.1

abbrev Matrix9 := Cache 9 (Cache 9 Int)

@[inline] def get9 (M : Matrix9) (i j : Fin 9) := (M.get i).get j

def matrix9 (weights : Cache n Int) (p : Grid n Packed) : Matrix9 :=
  cache fun i => cache fun j =>
    doubleMean weights.get (fun k s l b => gramEntry (cell p k s l b) i j)

def Role.compute (r : Role) (weights : Cache n Int) (p : Grid n SamplePoint) :=
  matrix9 weights (r.pack p)

end N18.Radial.MidCalc
