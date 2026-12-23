import N18.Radial.ChartLatitudeMotion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Curvature

theorem between_axes {D E : Rotation} {μ : ℝ} (hm : 0 < μ)
    (hd : μ ≤ D.w) (he : μ ≤ E.w) {x : ℝ} (h : x ∈ Icc D.h E.h) :
    ∃ M : Rotation, M.h = x ∧ μ ≤ M.w ∧ M.ε = D.ε := by
  have ht : μ^2 ≤ 1-x^2 := by
    rcases le_total x 0 with a|a
    · nlinarith only [D.norm,mul_nonneg (sub_nonneg.mpr h.1) (show 0 ≤ -(x+D.h) by
        linarith only [a,h.1]),pow_le_pow_left₀ hm.le hd 2]
    nlinarith only [E.norm,pow_le_pow_left₀ a h.2 2,pow_le_pow_left₀ hm.le he 2]
  have h0 := (sq_nonneg μ).trans ht
  exact ⟨⟨x,√(1-x^2),D.ε,by rw [Real.sq_sqrt h0];ring,D.unit⟩,
    rfl,(Real.le_sqrt hm.le h0).mpr ht,rfl⟩

/-- A uniform cost per unit of horizontal change on a longitude slice.
Subdividing the arc introduces no additive error. -/
def Speed (K : Bank.Rates) (l u μ δ : ℝ) (v : Axis → ℝ) : Prop :=
  ∀ (D E : Rotation), l ≤ D.h → E.h ≤ u → D.h ≤ E.h → μ ≤ D.w → μ ≤ E.w →
    D.ε = 1 → E.ε = 1 → (E.h-D.h)/μ ≤ δ →
    Stride D E (δ*((E.h-D.h)/μ)) ((E.h-D.h)/μ) →
    Transit K D E (fun i => ((E.h-D.h)/μ)*v i)

theorem Speed.arc {K : Bank.Rates} {l u μ δ : ℝ} {v : Axis → ℝ}
    (h : Speed K l u μ δ v) (hm : 0 < μ) (hs : 0 < δ) (ht : δ ≤ 1/10)
    {D E : Rotation} (hl : l ≤ D.h) (hu : E.h ≤ u) (hx : D.h ≤ E.h)
    (hd : μ ≤ D.w) (he : μ ≤ E.w) (dd : D.ε = 1) (ee : E.ε = 1) :
    Transit K D E (fun i => ((E.h-D.h)/μ)*v i) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((E.h-D.h)/(δ*μ))
  have hb : E.h-D.h < (n:ℝ)*(δ*μ) := (div_lt_iff₀ (mul_pos hs hm)).mp hn
  clear hn
  induction n generalizing D with
  | zero => simp at hb; linarith only [hx,hb]
  | succ n ih =>
    rcases le_or_gt ((E.h-D.h)/μ) δ with hs'|hs'
    · exact h D E hl hu hx hd he dd ee hs'
        (short_stride hm hd he hx (dd.trans ee.symm) hs' ht)
    have hm0 : D.h ≤ D.h+δ*μ := le_add_of_nonneg_right (mul_pos hs hm).le
    have hm1 : D.h+δ*μ ≤ E.h := by linarith only [(lt_div_iff₀ hm).mp hs']
    obtain ⟨M,hx',hw',he'⟩ := between_axes hm hd he ⟨hm0,hm1⟩
    rw [← hx'] at hm0 hm1
    have dd' := he'.trans dd
    have hq : (M.h-D.h)/μ ≤ δ := (div_le_iff₀ hm).mpr (by rw [hx',add_sub_cancel_left])
    have one := h D M hl (hm1.trans hu) hm0 hd hw' dd dd' hq
      (short_stride hm hd hw' hm0 he'.symm hq ht)
    have rest := ih (D := M) (hl.trans hm0) hm1 hw' dd' (by
      rw [Nat.cast_succ] at hb
      linarith only [hx',hb])
    exact (one.join rest).widen fun _ => le_of_eq (by ring)

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
