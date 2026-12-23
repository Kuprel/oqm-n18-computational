import N18.Radial.ChartTwoRestriction

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


namespace Context

theorem ordinaryTest_ok {C : Context} (e : C.restricted = true) (s : C.s = true)
    (a : C.ordinaryTest = true) : C.Two := by
  intro k hk z hz t x r y u hx hy px py ho hw
  have p := pairing e hk hz hx ho hw
  have b : C.b = true := by
    by_contra! h
    simp only [positive,factor,s,sign,h,Bool.false_eq_true,if_false,if_true,neg_one_mul] at px
    linarith only [px,p.nonneg]
  simp only [positive,factor,s,sign,b,if_true,one_mul] at py
  simp only [ordinaryTest,b,if_true,Bool.and_eq_true] at a
  have l := Line.check_ok a.1.1 hz
  have m := Line.check_ok a.1.2 hz
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] at l m
  have j := p.small py.le
  have v := tight_ask e hk hz hx (quarter_ok ⟨p.nonneg,j⟩ p.height hx.axis a.2)
  have w := tight_ask e hk hz hy (quarter_ok ⟨py.le,ho.trans j⟩ p.height hy.axis a.2)
  rw [available,income]
  linarith only [v,w,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hk.2),
    mul_le_mul_of_nonneg_left m hk.1]

end Context
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
