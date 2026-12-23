import N18.Radial.ChartTinyWindow
import N18.Radial.ChartNorthGround

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude
open Mesh Tiny North Fixed Fixed.Interval Fixed.Series 


variable (T : Tilt) {R : Frame} (hR : Interior R) (a : Bool)

def portion (a : Bool) (R : Frame) := coord T.c T.t a (latitude R) (longitude R)

def branchMass (a : Bool) (R : Frame) :=
  T.c * Hats.height R + sign a * beam T.c T.t R

include hR

theorem portion_range : |portion T a R| ≤ 1 := by
  rw [portion,T.coord_eq hR a,abs_mul]
  have e : |T.eps R a| = 1 := by
    rcases sq_eq_one_iff.mp (T.eps_sq R a) with v|v <;> simp [v]
  rw [e,one_mul]
  exact T.star_range hR a

theorem proportion : T.den a * portion T a R = branchMass T a R :=
  North.projected T.c T.t hR a (T.den_pos a)

theorem axis_lead : T.lead .axis R a = branchMass T a R := by
  rw [T.lead_eq,← proportion T hR a,portion,T.coord_eq hR a]
  simp only [Circle.root,Rat.cast_zero,sub_zero,mul_comm (T.den a)]

theorem raw_axis (S : Source) {d : ℝ} (hd : d ≠ 0) :
    raw (Chart.initial T.t).shape S.law.shape true d (T.c/d) T.c T.t a
      (latitude R) (longitude R) =
    branchMass T a R * T.rate .axis R a S d := by
  have v := T.raw_eq .axis R a hR S hd
  rw [axis_lead T hR a,show Circle.axis.polarity = 1 from rfl,one_mul] at v
  exact v

theorem aligned (S : Source) (d : ℝ) {X Z U M : Interval}
    (hx : X.Holds (portion T a R)) (hz : Z.Holds (Hats.height R))
    (hu : U.Holds (axial T.c T.t a)) (hm : M.Holds (T.mix a d)) :
    (Slopes.merged (Slopes.pack .axis (Source.first T.t).data) (Slopes.pack .axis S.data)
      .axis X Z U one M).Holds (T.rate .axis R a S d) := by
  have bound (p : Source) :
      ((Slopes.pack .axis p.data).read .axis X Z U one).Holds (T.localSlope .axis R a p) := by
    have e := Slopes.read_ok .axis p.data hx hz hu one_ok (portion_range T hR a) (one_pow 2)
    have eq : Circle.axis.slope p.data (portion T a R) (Hats.height R)
        (axial T.c T.t a) 1 = T.localSlope .axis R a p := by
      simp only [Tilt.localSlope,Circle.slope,Circle.straight,if_true,one_mul,
        portion,T.coord_eq hR a]
    rw [eq] at e
    exact e
  have h' : one.Holds ((1:ℝ)⁻¹) := by simpa using one_ok
  have r := span_ok h' hm zero_ok (bound S) (bound (Source.first T.t))
  rw [affine,div_one,mul_zero,add_zero,add_comm] at r
  exact r

end Chart.Latitude
end
end N18.Interpolation.LabelLaw.Ball
