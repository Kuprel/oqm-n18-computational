import N18.Radial.ChartMidProjectWords
import N18.Radial.ChartMidBranch

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Real

namespace Branch
variable (D : Branch) {w : Site}

def input (D : Branch) :=
  combineBoth D.straight D.positive (D.take true) (D.take false)

theorem near_term {x y : ℝ} {v : ℤ} (a : Bool) (h : Near v (w.offer D.straight a x y) 69000) :
    Near (MidCalc.take v (D.take a) D.positive) (D.term w a x y) 69000 := by
  by_cases e : D.take a
  · cases b : D.positive
    · simpa only [MidCalc.take,e,b,if_true,Bool.false_eq_true,if_false,term,N18.sign,
        neg_one_mul] using h.neg
    · simpa only [MidCalc.take,e,b,if_true,term,N18.sign,one_mul] using h
  · simp only [MidCalc.take,term,if_neg e]
    simpa only [real_zero] using (Near.exact 0).mono (by norm_num : (0:ℝ) ≤ 69000)

theorem near {z u v : ℤ} {x y : ℝ} (hw : w.Valid) (he : w.Tables)
    (hz : Near z (sin x) 16) (hu : Near u (cos x) 16)
    (hv : Near v (cos y) 16) (hb : |real v| ≤ 1) :
    Near (D.input ((w.axisWords true).atPoint z (product u v))
      ((w.axisWords false).atPoint z (product u v))) (D.level w x y) 138000 := by
  have e (a : Bool) := D.near_term a (Site.atPoint_near hw he a D.straight hz hu hv hb)
  exact ((e true).add (e false)).mono (by norm_num)

end Branch

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
