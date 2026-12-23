import N18.Radial.ChartMidDispatchPeak
import N18.Radial.ChartLatitudeStrips

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Peak
open Chart.Latitude Mesh Tiny North Fixed Fixed.Interval Fixed.Series 


variable (B : Chart.Latitude.Band) (a : Bool)

def sampleRange : Interval := ⟨0,(((Interval.ratio 13 5).mul (B.c.mul B.z)).mul (B.inv a)).b⟩
def mixBox := (one.sub (B.c.mul (Interval.ratio 50 3))).mul (B.inv a)
def eval (P Q : Slopes) :=
  Slopes.merged P Q .axis (sampleRange B a) B.z (B.direction a) one (mixBox B a)

variable {B} {T : Tilt} {R : Frame}

theorem sample (f : B.Fits T R) (hR : Interior R)
    (h : 0 ≤ branchMass T a R) (k : branchMass T a R ≤ 13/5*(T.c*Hats.height R)) :
    (sampleRange B a).Holds (portion T a R) := by
  have g : (Interval.ratio 13 5).Holds (13/5) := by
    simpa using (Interval.ratio_ok 13 (by decide : (0:ℤ) < 5))
  have j := (g.mul (f.c.mul f.z)).mul (f.inv a)
  have e : portion T a R = branchMass T a R * (T.den a)⁻¹ := by
    rw [← proportion T hR a,mul_comm (T.den a),mul_assoc,
      mul_inv_cancel₀ (T.den_pos a).ne',mul_one]
  rw [e]
  exact ⟨real_zero.le.trans (mul_nonneg h (inv_nonneg.mpr (T.den_pos a).le)),
    (mul_le_mul_of_nonneg_right k (inv_nonneg.mpr (T.den_pos a).le)).trans j.2⟩

theorem strong (f : B.Fits T R) (hR : Interior R) {r : ℝ}
    (g : r ≤ real (eval B a (Slopes.pack .axis (Source.first T.t).data)
      (Slopes.pack .axis Source.inner.data)).a) : Strong T R a r := by
  intro h k
  refine g.trans (aligned T hR a Source.inner (3/50) (sample a f hR h k) f.z ?_ ?_).1
  · rw [axial,div_eq_mul_inv]
    exact (f.c.add (f.t.flip a)).mul (f.inv a)
  · have hd : (Interval.ratio 50 3).Holds ((3/50:ℝ)⁻¹) := by
      convert Interval.ratio_ok 50 (by decide : (0:ℤ)<3) using 1
      norm_num
    simp only [Tilt.mix,div_eq_mul_inv]
    exact (one_ok.sub (f.c.mul hd)).mul (f.inv a)

end Chart.First.Inland.Peak
end
end N18.Interpolation.LabelLaw.Ball
