import N18.Radial.ChartIncForm

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


open Bank Chart.Lattice Fixed.Circle N18.Interpolation.LabelLaw.Ball.Offers


structure Rates where
  first : Interval
  slope : Interval
  delta : Interval
  change : Interval
  gap : Interval
  start : Interval

structure Rates.Holds (R : Rates) (d : ℝ) (ps : List Patch) (s b : Bool) (k : Fin 13) : Prop where
  first : R.first.Holds (sumInc (startId s b k) lowPairs)
  slope : R.slope.Holds (Zone.knotSlope d ps (startId s b k))
  delta : R.delta.Holds (Zone.changeBase s b k)
  change : R.change.Holds (Zone.changeSlope d ps s b k)
  gap : R.gap.Holds (Zone.gapInv s b k)
  start : R.start.Holds (Lattice.low s b k)

def makeRates (D E : Inputs) (L : Interval) (s b : Bool) (k : Fin 13) : Rates :=
  let e := startId s b k
  let f := nextId s b k
  let m (i : Fin 22) := ((count E i).sub (count D i)).mul L
  ⟨count D e,m e,(count D f).sub (count D e),(m f).sub (m e),
    (Lattice.dist s b k).inv,level e⟩

theorem makeRates_ok {D E : Inputs} {ps : List Patch} {L : Interval} {d : ℝ}
    (hd : D.test true lowPairs = true) (he : E.test false ps = true) (hl : L.Holds d⁻¹)
    (s b : Bool) (k : Fin 13) :
    (makeRates D E L s b k).Holds d ps s b k := by
  have m (i : Fin 22) : (((count E i).sub (count D i)).mul L).Holds (Zone.knotSlope d ps i) := by
    exact ((count_ok he i).sub (count_ok hd i)).mul hl
  exact ⟨count_ok hd _,m _,(count_ok hd _).sub (count_ok hd _),(m _).sub (m _),
    (Lattice.dist_ok s b k).inv (Lattice.dist_pos s b k),level_ok _⟩

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
