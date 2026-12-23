import N18.Radial.ChartLatitudeFluxBlend

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Curvature

/-- A bound per unit horizontal displacement on any subarc of a panel. -/
def Fare (K : Bank.Rates) (l r : ℝ) (v : Axis → ℝ) :=
  ∀ (D E : Rotation), l ≤ D.h → E.h ≤ r → D.h ≤ E.h →
    0 < D.w → 0 < E.w → D.ε = 1 → E.ε = 1 →
    Transit K D E (fun i => (E.h-D.h)*v i)

variable {K : Bank.Rates} {l m r μ δ : ℝ} {v u q : Axis → ℝ}

theorem Speed.fare (h : Speed K l r μ δ v) (hm : 0 < μ) (hs : 0 < δ)
    (ht : δ ≤ 1/10) (hw : ∀ x ∈ Icc l r, μ^2 ≤ 1-x^2)
    (hv : ∀ i, v i / μ ≤ q i) : Fare K l r q := by
  intro D E a b c d e f g
  have hd : μ ≤ D.w := by
    nlinarith only [D.norm,hw D.h ⟨a,c.trans b⟩,d,hm]
  have he : μ ≤ E.w := by
    nlinarith only [E.norm,hw E.h ⟨a.trans c,b⟩,e,hm]
  refine (h.arc hm hs ht a b c hd he f g).widen fun i => ?_
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hv i) (sub_nonneg.mpr c)

theorem Fare.widen (h : Fare K l r v) (hq : ∀ i, v i ≤ q i) : Fare K l r q :=
  fun D E a b c d e f g => (h D E a b c d e f g).widen fun i =>
    mul_le_mul_of_nonneg_left (hq i) (sub_nonneg.mpr c)

theorem Fare.pair (h : Fare K l m v) (k : Fare K m r v) : Fare K l r v := by
  intro D E a b c d e f g
  rcases le_total E.h m with x|x
  · exact h D E a x c d e f g
  rcases le_total m D.h with y|y
  · exact k D E y b c d e f g
  have hp := lt_min d e
  obtain ⟨M,hm,hw,hε⟩ := between_axes (D:=D) (E:=E) hp (min_le_left ..) (min_le_right ..) ⟨y,x⟩
  have le := h D M a hm.le (y.trans hm.ge) d (hp.trans_le hw) f (hε.trans f)
  have ri := k M E hm.ge b (hm.le.trans x) (hp.trans_le hw) e (hε.trans f) g
  exact (le.join ri).widen fun i => le_of_eq (by ring)

theorem Fare.combine (h : Fare K l m u) (k : Fare K m r v)
    (hl : ∀ i, u i ≤ q i) (hr : ∀ i, v i ≤ q i) : Fare K l r q :=
  (h.widen hl).pair (k.widen hr)

theorem fare_square (a : μ^2 ≤ 1-l^2) (b : μ^2 ≤ 1-r^2)
    (x : ℝ) (hx : x ∈ Icc l r) : μ^2 ≤ 1-x^2 := by
  rcases le_total x 0 with h|h
  · nlinarith only [a,mul_nonneg (sub_nonneg.mpr hx.1)
      (show 0 ≤ -(x+l) by linarith only [hx.1,h])]
  nlinarith only [b,pow_le_pow_left₀ h hx.2 2]


end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
