import N18.Radial.ChartTinyArchCurved

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Column
open TinyNative.Delta.Rank

open TinyNative.Delta.Curve

theorem locate {v : TinyNative.Vec} {u : Values} {es : Shelf Curve.Data}
    {ss : List Rank.Segment} {l : ℤ} {t : ℝ}
    (h : Curve.covers v u es l ss = true) (hl : (l:ℝ) ≤ TinyNative.Delta.scale*t) :
    ∃ l' s, Curve.passed v u es l' s = true ∧ (l':ℝ) ≤ TinyNative.Delta.scale*t ∧
      (0 < s.high → (TinyNative.Delta.scale:ℝ)*t ≤ s.high) := by
  induction ss generalizing l with
  | nil => simp [Curve.covers] at h
  | cons a ss ih =>
    rw [Curve.covers,Bool.and_eq_true] at h
    rcases le_or_gt ((TinyNative.Delta.scale:ℝ)*t) a.high with e|e
    · exact ⟨l,a,h.1,hl,fun _ => e⟩
    rcases le_or_gt a.high 0 with g|g
    · exact ⟨l,a,h.1,hl,fun k => (not_lt.mpr g k).elim⟩
    exact ih (by simpa only [decide_eq_false (not_le.mpr g),Bool.false_or] using h.2) e.le

theorem spending {t : ℝ} {l : ℤ} {e z : ℚ}
    (hx : 0 ≤ t) (hl : (l:ℝ) ≤ TinyNative.Delta.scale*t) (h : z ≤ 1)
    (g : 2*e*(27/2000) ≤ (1-z)*toQ l) :
    (z:ℝ)*t^2 + 2*t*e*(27/2000) ≤ t^2 := by
  have ha : (toQ l:ℝ) ≤ t := by
    rw [toQ_real,div_le_iff₀ scale_pos,mul_comm]
    exact hl
  have hb : (z:ℝ) ≤ 1 := by exact_mod_cast h
  have hc : 2*(e:ℝ)*(27/2000) ≤ (1-(z:ℝ))*(toQ l:ℝ) := by
    have h' : ((2*e*(27/2000):ℚ):ℝ) ≤ (((1-z)*toQ l:ℚ):ℝ) := Rat.cast_le.mpr g
    push_cast at h'
    exact h'
  have hd := hc.trans (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hb))
  linarith only [mul_le_mul_of_nonneg_left hd hx]

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
