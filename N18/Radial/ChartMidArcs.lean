import N18.Radial.ChartMidExecute

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open N18.Radial.Fast (cache save4 at4)

namespace Shelf

/-- Latitude and longitude endpoints and all admissible quadrature nodes
can be shared by every pane on a common interval. -/
structure Arc where
  a : ℤ
  b : ℤ
  left : MidCalc.Circle
  mid : MidCalc.Circle
  right : MidCalc.Circle
  k2 : Knots 2 MidCalc.Circle
  k3 : Knots 3 MidCalc.Circle
  k4 : Knots 4 MidCalc.Circle
  k5 : Knots 5 MidCalc.Circle
  k7 : Knots 7 MidCalc.Circle

def arc (a b : ℤ) : Arc :=
  ⟨a,b,circular a,circular ((a+b)/2),circular b,
   knots (Rule.rule2.compass a b),knots (Rule.rule3.compass a b),
   knots (Rule.rule4.compass a b),knots (Rule.rule5.compass a b),
   knots (Rule.rule7.compass a b)⟩

def ends (x y : Arc) : Edges := ⟨x.a,x.b,y.a,y.b⟩

def take (U : Focus) (x y : Arc) (R : Fast.Four Role) : Fast.Four Matrix9 :=
  let E := ends x y
  if E.fits 2048 then Limb.tables U.a U.b x.k2 y.k2 (cache Rule.rule2.masses) R else
  if E.fits 256 then Limb.tables U.a U.b x.k3 y.k3 (cache Rule.rule3.masses) R else
  if E.fits 64 then Limb.tables U.a U.b x.k4 y.k4 (cache Rule.rule4.masses) R else
  if E.fits 32 then Limb.tables U.a U.b x.k5 y.k5 (cache Rule.rule5.masses) R else
    Limb.tables U.a U.b x.k7 y.k7 (cache Rule.rule7.masses) R

theorem take_eq (U : Focus) (E : Edges) (R : Fast.Four Role) :
    take U (arc E.a E.b) (arc E.c E.d) R =
      Limb.tables U.a U.b (knots (E.formula.2.compass E.a E.b))
        (knots (E.formula.2.compass E.c E.d)) (cache E.formula.2.masses) R := by
  let run : (Σ n, Rule n) → Fast.Four Matrix9 := fun J =>
    Limb.tables U.a U.b (knots (J.2.compass E.a E.b)) (knots (J.2.compass E.c E.d))
      (cache J.2.masses) R
  have e : run E.formula =
      if E.fits 2048 then run ⟨2,Rule.rule2⟩ else
      if E.fits 256 then run ⟨3,Rule.rule3⟩ else
      if E.fits 64 then run ⟨4,Rule.rule4⟩ else
      if E.fits 32 then run ⟨5,Rule.rule5⟩ else run ⟨7,Rule.rule7⟩ := by
    simp only [Edges.formula,apply_ite run]
  exact e.symm

def edgeShot (A : MidCalc.Axis) (t v : MidCalc.Circle) :=
  (Span.pt (A.project t.sin (MidCalc.product t.cos v.cos))).pad 64

def projection (A : MidCalc.Axis) (x y : Arc) :=
  let l := (edgeShot A x.left y.left).join (edgeShot A x.left y.right)
  let r := (edgeShot A x.right y.left).join (edgeShot A x.right y.right)
  (l.join r).pad (Edges.drift x.a x.b + Edges.drift y.a y.b)

theorem projection_eq (A : MidCalc.Axis) (E : Edges) :
    projection A (arc E.a E.b) (arc E.c E.d) = E.projected A := rfl

def faceChoices (U : Focus) (x y : Arc) : Fast.Four Choice :=
  let z := MidCalc.product x.mid.cos y.mid.cos
  let a := U.a.axis.project x.mid.sin z
  let b := U.b.axis.project x.mid.sin z
  save4 fun p s => if s then side a p else side b p

theorem choices_eq (U : Focus) (E : Edges) :
    faceChoices U (arc E.a E.b) (arc E.c E.d) = choose U E := rfl

end Shelf

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
