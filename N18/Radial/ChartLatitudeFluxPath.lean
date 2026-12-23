import N18.Radial.ChartLatitudeFluxTravel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

namespace Travel
variable {K : Bank.Rates} {T : Tilt} {l r m x y : ℝ} {v : Axis → ℝ}

theorem narrow (h : Travel K T l r v) (hx : l ≤ x) (hy : y ≤ r) :
    Travel K T x y v :=
  fun D E a b u w z d e p q => h D E a b u w z d e (hx.trans p) (q.trans hy)

theorem pair (h : Travel K T l m v) (k : Travel K T m r v) : Travel K T l r v := by
  intro D E a b ha hb hab hd he hl hr d e f g
  rcases le_total E.h m with p|p
  · exact h D E a b ha hb hab hd he hl p d e f g
  rcases le_total m D.h with q|q
  · exact k D E a b ha hb hab hd he q hr d e f g
  obtain ⟨u,hu,heq⟩ := track_split ha hab (m := m) ⟨hd.le.trans q,p.trans he.ge⟩
  have h₀ := lt_min d e
  obtain ⟨M,hm,hw,hε⟩ := between_axes (D:=D) (E:=E) h₀
    (min_le_left ..) (min_le_right ..) ⟨q,p⟩
  have h₁ := h₀.trans_le hw
  have h₂ := hε.trans f
  have h₃ := heq.trans hm.symm
  have hl' := h D M a u ha (hu.2.trans hb) hu.1 hd h₃ hl hm.le d h₁ f h₂
  have hr' := k M E u b (ha.trans hu.1) hb hu.2 h₃ he hm.ge hr h₁ e h₂ g
  exact (hl'.join hr').widen (fun i => le_of_eq (by ring))

end Travel

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
