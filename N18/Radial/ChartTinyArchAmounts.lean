import N18.Radial.ChartTinyArchRatio

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


open Fixed Fixed.Interval

variable {A : Arc} {a b : ℝ}
theorem Calibrated.integral (g : Calibrated A a b) (r : Factor) (j : Fin 3) :
    (factorCost r A j).interval.Holds (∫ y in Icc a b, periodic r j y ∂unitLaw) := by
  unfold factorCost periodic
  split
  · have hl := point_ok r.lo
    have hu := point_ok r.hi
    rw [signal_mean g.left g.right g.mono]
    simp only [moment,pow_two]
    fin_cases j
    · change (((Fast.Word.point r.hi).prod (Fast.Word.point r.hi)).prod A.second).half.interval.Holds _
      simp only [Fast.Word.half_ok,Fast.Word.prod_ok,Fast.Word.point_ok]
      exact (((hu.mul hu).mul g.snd).half : _)
    · change ((Fast.Word.point r.hi).prod (A.first.sub ((Fast.Word.point r.lo).prod A.second))).interval.Holds _
      simp only [Fast.Word.prod_ok,Fast.Word.sub_ok,Fast.Word.point_ok]
      exact hu.mul (g.fst.sub (hl.mul g.snd))
    · change ((A.span.sub ((Fast.Word.point r.lo).two.prod A.first)).add (((Fast.Word.point r.lo).prod (Fast.Word.point r.lo)).prod A.second)).half.interval.Holds _
      simp only [Fast.Word.prod_ok,Fast.Word.sub_ok,Fast.Word.add_ok,Fast.Word.half_ok,
        Fast.Word.point_ok,Fast.Word.two_ok]
      exact ((g.span.sub (hl.two.mul g.fst)).add ((hl.mul hl).mul g.snd)).half
  rw [Fast.Word.half_ok,unitLaw,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc g.left g.right),setIntegral_const,
    Real.volume_real_Icc_of_le g.mono,smul_eq_mul,mul_one_div]
  exact g.span.half

theorem Calibrated.amount (g : Calibrated A a b) {w : Fast.Word} {k : ℝ}
    (hw : w.interval.Holds k⁻¹) (r : Factor) (j : Fin 3) (L : ℚ) :
    ((∫ y in Icc a b, periodic r j y ∂unitLaw) / k) * (L:ℝ) ≤
      ((TinyNative.Delta.amounts r A w L).get j:ℝ) := by
  have hn := ((g.integral r j).mul hw).mul (Series.coefficient_ok L)
  rw [TinyNative.Delta.amounts,Native.get_ofFn,Rat.cast_max,Rat.cast_zero,rat_eq,Fast.Word.b_ok,
    Fast.Word.prod_ok,Fast.Word.prod_ok,Native.coefficient_eq,div_eq_mul_inv]
  exact hn.2.trans (le_max_right _ _)

theorem amount_nn (r : Factor) (A : Arc) (w : Fast.Word) (L : ℚ) (j : Fin 3) :
    0 ≤ (TinyNative.Delta.amounts r A w L).get j := by
  rw [TinyNative.Delta.amounts,Native.get_ofFn]
  exact le_max_left _ _

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
