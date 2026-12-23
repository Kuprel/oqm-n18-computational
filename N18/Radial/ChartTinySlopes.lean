import N18.Radial.ChartTinyRamps
import N18.Radial.ChartSeriesSpan
import N18.Radial.ChartSafeInterval

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Fixed Fixed.Interval Mesh


theorem Tilt.star_range (T : Tilt) {R : Frame} (hR : Interior R) (a : Bool) :
    |T.star R a| ≤ 1 := by
  let p := (1+T.c)/2
  have hp : 1/2 ≤ p := by dsimp [p]; linarith only [T.bias.1]
  have hq : p < 1 := by dsimp [p]; linarith only [T.bias.2]
  have e : N18.bias p = T.c := by dsimp [p,N18.bias]; ring
  have h := dot_bounds (conditional hp hq (Threshold.tilt T.t T.tilt) a) (capAxis R)
  rw [Chart.projection hp hq T.tilt hR a,e,T.coord_eq hR a] at h
  have hh := abs_le.mpr h
  have q : |T.eps R a| = 1 := by
    rcases sq_eq_one_iff.mp (T.eps_sq R a) with v|v <;> simp [v]
  rwa [abs_mul,q,one_mul] at hh

/-- The three scalar functions used to evaluate each signed quotient in
a root chart. They use the same signed power-series trees as the price
checks. -/
structure Slopes where
  base : Fixed.Series.Table
  lat : Fixed.Series.Table
  axis : Fixed.Series.Table

namespace Slopes
open Fixed.Series

def pack (C : Circle) (p : Ball.Data) : Slopes :=
  if C.straight then
    ⟨fromPower (C.quotient p.R),
     fromPower (C.quotient p.V),
     fromPower (Power.sub p.V (C.quotient p.U))⟩
  else
    ⟨fromPower (C.quotient p.K),fromPower (C.quotient p.L),fromPower []⟩

def read (B : Slopes) (C : Circle) (X Z U E : Interval) : Interval :=
  if C.straight then
    let Y := (E.mul X).intersect one.sym
    ((B.base.query true Y).sub (Z.mul (B.lat.query true Y))).add
      (U.mul (B.axis.query true Y))
  else
    let v := (B.base.query true X).add ((E.mul Z).mul (B.lat.query true X))
    if C = .half then v.opp else v

theorem read_ok (C : Circle) (p : Ball.Data) {X Z U E : Interval} {x z u η : ℝ}
    (hx : X.Holds x) (hz : Z.Holds z) (hu : U.Holds u) (he : E.Holds η)
    (h : |x| ≤ 1) (hη : η^2 = 1) :
    ((pack C p).read C X Z U E).Holds (C.slope p x z u η) := by
  have a : |η| = 1 := by rcases sq_eq_one_iff.mp hη with e|e <;> simp [e]
  have h' : |η*x| ≤ 1 := by rwa [abs_mul,a,one_mul]
  have hy := (he.mul hx).inter (one_ok.sym h')
  by_cases hc : C.straight = true
  · have q := ((fromPower_ok (C.quotient p.R)).query true hy (abs_le.mp h')).sub
      (hz.mul ((fromPower_ok (C.quotient p.V)).query true hy (abs_le.mp h')))
    have k := q.add (hu.mul ((fromPower_ok (Power.sub p.V (C.quotient p.U))).query
      true hy (abs_le.mp h')))
    simpa only [read,pack,Circle.slope,hc,if_true,Power.val_sub] using k
  have q := ((fromPower_ok (C.quotient p.K)).query true hx (abs_le.mp h)).add
    ((he.mul hz).mul ((fromPower_ok (C.quotient p.L)).query true hx (abs_le.mp h)))
  simp only [read,pack,Circle.slope,if_neg hc]
  by_cases e : C = .half
  · rw [if_pos e,show C.polarity = -1 by rw [e]; rfl,neg_one_mul]
    exact q.opp
  · rw [if_neg e,show C.polarity = 1 by cases C <;> simp_all [Circle.polarity],one_mul]
    exact q

def merged (P Q : Slopes) (C : Circle) (X Z U E M : Interval) :=
  span one M zero (Q.read C X Z U E) (P.read C X Z U E)

theorem merged_ok (T : Tilt) (C : Circle) {R : Frame} (hR : Interior R) (a : Bool)
    (S : Source) (d : ℝ) {X Z U E M : Interval}
    (hx : X.Holds (T.star R a)) (hz : Z.Holds (Hats.height R))
    (hu : U.Holds (axial T.c T.t a)) (he : E.Holds (T.eps R a))
    (hm : M.Holds (T.mix a d)) :
    (merged (pack C (Source.first T.t).data) (pack C S.data) C X Z U E M).Holds
      (T.rate C R a S d) := by
  have h (p : Source) : ((pack C p.data).read C X Z U E).Holds (T.localSlope C R a p) :=
    read_ok C _ hx hz hu he (T.star_range hR a) (T.eps_sq R a)
  have h' : one.Holds ((1:ℝ)⁻¹) := by simpa using one_ok
  have r := span_ok h' hm zero_ok (h S) (h (Source.first T.t))
  rw [affine,div_one,mul_zero,add_zero,add_comm] at r
  exact r

end Slopes

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
