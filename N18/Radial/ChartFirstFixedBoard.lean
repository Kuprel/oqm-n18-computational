import N18.Radial.ChartFirstFixedAngleProof
import N18.Radial.ChartFirstJetCacheProof

namespace N18.Radial.Fast.FixedAngle

open N18.Interpolation.LabelLaw.Ball.Chart

variable (L : Lattice.Layout)

def direction (k : Fin (numCols L)) : Direction :=
  let y := (sc (Fixed.Circle.subdivide 0 Fixed.Circle.pi57 L.cols k.val)).2
  let t := L.horizontal
  ⟨Word.encode y,keep6 (fun s => (Fixed.Interval.angular y t s).b),L.divisor k⟩

theorem direction_eq : direction L = Fast.direction L := by
  funext k
  simp only [direction,Fast.direction,Lattice.Layout.bearing,sc_eq]

def heights :=
  let V := cache Fixed.Circle.level
  cache fun i : Fin 13 =>
    let w := save4 (knot V i)
    let n := L.rows i
    let a := Lattice.tick i.val
    let b := Lattice.tick (i.val+1)
    let d := L.vertical i
    fun j : ℕ =>
      let v := sc (Fixed.Circle.subdivide a b n j)
      Latitude.mk (Word.encode v.1) (Word.encode v.2) (heightFactor v.1 v.2 d n j).b
        (save4 (stripAt w d v.1))

theorem heights_eq : heights L = latitudes L := by
  simp only [heights,latitudes,sc_eq]

def board :=
  let v := heights L
  PriceRows.Layout.setup (r:=numRows L) guide (fun i j => v.get i j.val) (direction L)

theorem board_eq : board L = PriceRows.Layout.board L := by
  simp only [board,PriceRows.Layout.board,heights_eq,direction_eq]

end N18.Radial.Fast.FixedAngle
