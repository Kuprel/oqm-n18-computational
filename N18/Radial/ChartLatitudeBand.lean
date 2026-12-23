import N18.Radial.ChartLatitudeStrong

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude
open Mesh Tiny North Fixed Fixed.Interval Fixed.Series 


structure Band where
  c : Interval
  t : Interval
  z : Interval

namespace Band

variable (B : Band) (a : Bool)

def inv := (one.add ((B.c.flip a).mul B.t)).positive
def range : Interval := ⟨0,(((Interval.ratio 12 5).mul (B.c.mul B.z)).mul (B.inv a)).b⟩
def direction := (B.c.add (B.t.flip a)).mul (B.inv a)
def fraction := (one.sub (B.c.mul (Interval.ratio 100 7))).mul (B.inv a)
def eval (P Q : Slopes) :=
  Slopes.merged P Q .axis (B.range a) B.z (B.direction a) one (B.fraction a)

structure Fits (T : Tilt) (R : Frame) : Prop where
  c : B.c.Holds T.c
  t : B.t.Holds T.t
  z : B.z.Holds (Hats.height R)

variable {B} {T : Tilt} {R : Frame}

theorem Fits.inv (f : B.Fits T R) : (B.inv a).Holds (T.den a)⁻¹ :=
  (one_ok.add ((f.c.flip a).mul f.t)).positive (T.den_low a)

theorem Fits.sample (f : B.Fits T R) (hR : Interior R)
    (h : 0 ≤ branchMass T a R) (k : branchMass T a R ≤ 12/5*(T.c*Hats.height R)) :
    (B.range a).Holds (portion T a R) := by
  have g : (Interval.ratio 12 5).Holds (12/5) := by
    simpa using (Interval.ratio_ok 12 (by decide : (0:ℤ) < 5))
  have j := (g.mul (f.c.mul f.z)).mul (f.inv a)
  have e : portion T a R = branchMass T a R * (T.den a)⁻¹ := by
    rw [← proportion T hR a,mul_comm (T.den a),mul_assoc,
      mul_inv_cancel₀ (T.den_pos a).ne',mul_one]
  rw [e]
  exact ⟨real_zero.le.trans (mul_nonneg h (inv_nonneg.mpr (T.den_pos a).le)),
    (mul_le_mul_of_nonneg_right k (inv_nonneg.mpr (T.den_pos a).le)).trans j.2⟩

theorem Fits.strong (f : B.Fits T R) (hR : Interior R) {r : ℝ}
    (g : r ≤ real (B.eval a (Slopes.pack .axis (Source.first T.t).data)
      (Slopes.pack .axis Source.outer.data)).a) : Strong T R a r := by
  intro h k
  refine g.trans (aligned T hR a Source.outer (7/100) (f.sample a hR h k) f.z ?_ ?_).1
  · rw [axial,div_eq_mul_inv]
    exact (f.c.add (f.t.flip a)).mul (f.inv a)
  · have hd : (Interval.ratio 100 7).Holds ((7/100:ℝ)⁻¹) := by
      convert Interval.ratio_ok 100 (by decide : (0:ℤ)<7) using 1
      norm_num
    simp only [Tilt.mix,div_eq_mul_inv]
    exact (one_ok.sub (f.c.mul hd)).mul (f.inv a)

end Band

end Chart.Latitude
end
end N18.Interpolation.LabelLaw.Ball
