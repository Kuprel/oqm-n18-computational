import N18.Radial.ChartLatitudeMeridian
import N18.Radial.ChartLatitudeFluxCredit
import N18.Radial.ChartTinyFocusBuckets

namespace N18.Radial.TinyNative.Delta.Meridian
open Quick Shifted

/-- A projected panel with the data shared by all iterations. -/
structure Sector where
  band : Band
  source : Position
  arc : Arc
  scale : Fast.Word

def slope (B : Band) := B.a - 1/10000000

def spanAt (D : Key → Node) (p w : Axis → Rat) (A : Sector) :=
  A.band.limit D p w (slope A.band)

def gains (A : Sector) (x : Rat) :=
  moments A.source A.arc A.scale (max A.band.low x - A.band.low)

def portion (P : Vane.Pane) (q : Row Rat) (i : Axis) :=
  max 0 (up (mean P q i))

def payKey (P : Vane.Pane) (q : Row Rat) (v : Meter.Grid) (k : Key × Rat) : Meter.Grid :=
  let side := fun b => Vector.ofFn fun i : Fin 3 => portion P q (k.1,b,i)
  ⟨pay v.pos (side true) (k.1,1),pay v.neg (side false) (k.1,1)⟩

def collect (v : Meter.Grid) (P : Vane.Pane) (q : Row Rat) : Meter.Grid :=
  P.e.caps.foldl (payKey P q) v

def add (D : Key → Node) (p w : Axis → Rat) (v : Meter.Grid) (A : Sector) :=
  let x := spanAt D p w A
  if x ≤ A.band.low then v else collect v A.band.P (gains A x)

@[noinline] def sumGrid (D : Key → Node) (p w : Axis → Rat) (zs : List Sector) :=
  let v := zs.foldl (add D p w) (Index.mk empty empty)
  tabulate fun i => rat (v.get i)

@[noinline] def clear (D : Key → Node) (p w : Axis → Rat) (zs : List Sector) :=
  zs.all fun z => decide (spanAt D p w z ≤ z.band.low)

end N18.Radial.TinyNative.Delta.Meridian
