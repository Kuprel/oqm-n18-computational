import N18.Radial.ChartMidFour

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open N18.Radial.Fast (Four at4 save4)

theorem Edges.half_fit {E : Edges} (f : E.fits 16) (s : Bool) :
    (E.lower s).fits 16 ∧ (E.upper s).fits 16 := by
  have z := of_decide_eq_true f
  change E.width * 16 ≤ unit at z
  unfold width unit at z
  have l := le_max_left (E.b-E.a) (E.d-E.c)
  have r := le_max_right (E.b-E.a) (E.d-E.c)
  cases s <;> simp only [fits,width,lower,upper,if_true,Bool.false_eq_true,if_false,
    unit,decide_eq_true_eq] <;> constructor <;> omega

def crossed (I : Span) (x : ℤ) := decide (I.low ≤ x + gap ∧ x - gap ≤ I.high)

def divides (I : Span) :=
  crossed I (-unit*37/40) || crossed I (-unit/2) || crossed I 0 ||
    crossed I (unit/2) || crossed I (unit*37/40)

def mixed (U : Focus) (E : Edges) :=
  divides (E.projected U.a.axis) || divides (E.projected U.b.axis)

def side (v : ℤ) (p : Fast.Pair) :=
  let a := mag v
  let f := decide (p.1 = false ∧ unit/2 < a ∧ a < unit*37/40)
  (decide (0 ≤ v) != f) == p.2

def choose (U : Focus) (E : Edges) : Fast.Four Choice :=
  let x := circular ((E.a+E.b)/2)
  let y := circular ((E.c+E.d)/2)
  let z := MidCalc.product x.cos y.cos
  let a := U.a.axis.project x.sin z
  let b := U.b.axis.project x.sin z
  save4 fun p s => if s then side a p else side b p

def group (U : Focus) (i : Fin 13) (E : Edges) :=
  quartet U E i (at4 (choose U E))

def pairGroup (a b : Four Summary) :=
  save4 fun p => (at4 a p).join (at4 b p)

def refineGrid (U : Focus) (i : Fin 13) : ℕ → Edges → Four Summary
  | 0,E => group U i E
  | n+1,E =>
    if mixed U E then
      let l := E.lower true
      let u := E.upper true
      pairGroup
        (pairGroup (refineGrid U i n (l.lower false)) (refineGrid U i n (l.upper false)))
        (pairGroup (refineGrid U i n (u.lower false)) (refineGrid U i n (u.upper false)))
    else group U i E

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
