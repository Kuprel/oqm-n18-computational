import N18.Radial.ChartTinyArchCenterBound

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
theorem locate_midpoint {v : TinyNative.Vec} {m : Rank.Model} {w r : Values} {es : Shelf Curve.Data}
    {ss : List Rank.Segment} {l : ℤ} {t : ℝ}
    (h : Midpoint.covers v m w r es l ss = true) (hl : (l:ℝ) ≤ TinyNative.Delta.scale*t) :
    ∃ l' s, Midpoint.passed v m w r es l' s = true ∧ (l':ℝ) ≤ TinyNative.Delta.scale*t ∧
      (0 < s.high → (TinyNative.Delta.scale:ℝ)*t ≤ s.high) := by
  induction ss generalizing l with
  | nil => simp [Midpoint.covers] at h
  | cons a ss ih =>
    rw [Midpoint.covers,Bool.and_eq_true] at h
    rcases le_or_gt ((TinyNative.Delta.scale:ℝ)*t) a.high with e|e
    · exact ⟨l,a,h.1,hl,fun _ => e⟩
    rcases le_or_gt a.high 0 with g|g
    · exact ⟨l,a,h.1,hl,fun k => (not_lt.mpr g k).elim⟩
    exact ih (by simpa only [decide_eq_false (not_le.mpr g),Bool.false_or] using h.2) e.le



theorem midpoint_budget {v : TinyNative.Vec} {m : Rank.Model} {w r : Values} {es : Shelf Curve.Data}
    {ss : List Rank.Segment} {t : ℝ}
    (h : Midpoint.covers v m w r es 0 ss = true) (ht : 0 ≤ t) :
    ∃ l s x, TinyNative.Delta.Bound.passed v m w r es l s = true ∧ 0 ≤ (x:ℝ) ∧
      (l:ℝ) ≤ TinyNative.Delta.scale*x ∧ (0 < s.high → (TinyNative.Delta.scale:ℝ)*x ≤ s.high) ∧
      ((spends (TinyNative.Delta.Bound.marks v m w r es l s):ℚ):ℝ)*x^2 +
        2*x*s.eta*(27/2000) + (t-x)^2 ≤ x^2 := by
  obtain ⟨l,s,h,hl,hh⟩ := locate_midpoint h (by simpa using mul_nonneg scale_pos.le ht)
  rw [Midpoint.passed] at h
  split at h
  · next g =>
    let c := Midpoint.sample l s
    have sc : (TinyNative.Delta.scale:ℝ) * (toQ c.high:ℝ) = c.high := by
      rw [toQ_real,mul_div_cancel₀ _ scale_pos.ne']
    obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp h
    obtain ⟨u,k⟩ := safe_cost b hl (hh g.2)
    exact ⟨c.high,c,toQ c.high,a,u,sc.ge,fun _ => sc.le,k⟩
  refine ⟨l,s,t,h,ht,hl,hh,?_⟩
  dsimp only [TinyNative.Delta.Bound.passed] at h
  have p := of_decide_eq_true ((Bool.and_eq_true ..).mp h).2
  simpa only [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] using spending ht hl p.2.1 p.2.2

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
