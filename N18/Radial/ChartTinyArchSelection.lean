import N18.Radial.ChartTinyArchBroad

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

variable {D A : Set Table} {d : Table → ℝ} {bs : List Block} {w c : Values}

theorem assign_bound (g : Cover d D bs) (hw : ∀ i, 0 < vector w i)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (sub : ∀ᵐ t ∂tableLaw.restrict A, t ∈ D)
    (hc : ∀ i, 0 ≤ vector c i) (hr : ∀ i, 0 < vector (Reserve.charges c bs w) i)
    (i : Axis) :
    (Credit.residual (Cap.twin (masses A)) (vector c) i)^2 ≤
      vector (Reserve.charges c bs w) i * assigned d A w i := by
  refine square_cost (hr i) ?_
  intro a ha
  have h := (Credit.price g hw hc i ha (hr i)).integral (((Cap.mid_int _).const_mul _).sub
    (portion_int hw hd hi _)).integrableOn sub
  simp only [balance] at h
  rw [integral_sub ((Cap.mid_int _).const_mul _).integrableOn
    (portion_int hw hd hi _).integrableOn,integral_const_mul,Cap.mid_total] at h
  unfold assigned
  linarith only [h]

theorem choose_min {x y : ℤ} {A B t : ℝ}
    (hx : A ≤ B + (toQ x:ℝ)*t) (hy : A ≤ B + (toQ y:ℝ)*t) :
    A ≤ B + (toQ (min x y):ℝ)*t := by
  rcases le_total x y with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

theorem locate_limit {v : TinyNative.Vec} {m : Rank.Model} {w r : Values} {es : Shelf Curve.Data}
    {ss : List Rank.Segment} {l : ℤ} {t : ℝ}
    (h : TinyNative.Delta.Bound.covers v m w r es l ss = true) (hl : (l:ℝ) ≤ TinyNative.Delta.scale*t) :
    ∃ l' s, TinyNative.Delta.Bound.passed v m w r es l' s = true ∧ (l':ℝ) ≤ TinyNative.Delta.scale*t ∧
      (0 < s.high → (TinyNative.Delta.scale:ℝ)*t ≤ s.high) := by
  induction ss generalizing l with
  | nil => simp [TinyNative.Delta.Bound.covers] at h
  | cons a ss ih =>
    rw [TinyNative.Delta.Bound.covers,Bool.and_eq_true] at h
    rcases le_or_gt ((TinyNative.Delta.scale:ℝ)*t) a.high with e|e
    · exact ⟨l,a,h.1,hl,fun _ => e⟩
    rcases le_or_gt a.high 0 with g|g
    · exact ⟨l,a,h.1,hl,fun k => (not_lt.mpr g k).elim⟩
    exact ih (by simpa only [decide_eq_false (not_le.mpr g),Bool.false_or] using h.2) e.le


end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
