import N18.Radial.ChartMidMixed
import N18.Radial.ChartMidRoot

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real MidCalc

namespace Site

variable (w : Site)

def axialI (a : Bool) := Fixed.Circle.round (w.axialQ a)
def transI (a : Bool) :=
  let q := MidCalc.root (1-(w.axialQ a)^2)
  if a then q else -q

theorem axial_near (a : Bool) : Near (w.axialI a) (axial w.c w.t a) 1 :=
  by simpa only [axialI,axialQ_cast] using rounded (w.axialQ a)

variable {w}

theorem square_trans (h : w.Valid) (a : Bool) :
    ((1-(w.axialQ a)^2:ℚ):ℝ) = transverse w.c w.t a ^ 2 := by
  push_cast
  rw [axialQ_cast]
  linarith only [unit h a]

theorem trans_bound (h : w.Valid) (a : Bool) : |transverse w.c w.t a| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
  linarith only [unit h a,sq_nonneg (axial w.c w.t a)]

theorem trans_near (h : w.Valid) (a : Bool) : Near (w.transI a) (transverse w.c w.t a) 1 := by
  have e := square_trans h a
  have hn : 0 ≤ 1-(w.axialQ a)^2 := Rat.cast_nonneg.mp ((sq_nonneg _).trans e.ge)
  have q := root_error _ hn
  rw [e,sqrt_sq_eq_abs] at q
  have ht := tilt_ok h
  have hc : 0 ≤ w.c := (w.interval h).1
  have hl : w.c*w.t < 1 := (mul_le_of_le_one_right hc ht.2).trans_lt
    ((w.interval h).2.trans_lt (w.endpoints.2.trans_lt (by norm_num)))
  cases a
  · have hz : transverse w.c w.t false ≤ 0 := by
      simp only [transverse,N18.sign,Bool.false_eq_true,if_false,neg_mul,one_mul]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by linarith)
    rw [abs_of_nonpos hz] at q
    simpa only [transI,Bool.false_eq_true,if_false,neg_neg] using q.neg
  · have hz : 0 ≤ transverse w.c w.t true := by
      simp only [transverse,N18.sign,if_true,one_mul]
      have := ht.1
      positivity
    rw [abs_of_nonneg hz] at q
    exact q

end Site

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
