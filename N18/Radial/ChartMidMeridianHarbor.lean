import N18.Radial.ChartLatitudeFluxCheck

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1150000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

namespace Harbor

def Path (K : Bank.Rates) (l r : ℝ) (F : ℝ → Axis → ℝ) : Prop :=
  ∀ D E : Rotation, l ≤ D.h → E.h ≤ r → D.h ≤ E.h →
    0 < D.w → 0 < E.w → D.ε = 1 → E.ε = 1 →
    Transit K D E (fun i => F E.h i - F D.h i)

variable {K : Bank.Rates} {l m r : ℝ} {F G : ℝ → Axis → ℝ}

theorem Path.join (h : Path K l m F) (k : Path K m r F) : Path K l r F := by
  intro D E a b c d e f g
  rcases le_total E.h m with p|p
  · exact h D E a p c d e f g
  rcases le_total m D.h with q|q
  · exact k D E q b c d e f g
  have h₀ := lt_min d e
  obtain ⟨M,hm,hw,hε⟩ := between_axes (D:=D) (E:=E) h₀
    (min_le_left ..) (min_le_right ..) ⟨q,p⟩
  have w := h₀.trans_le hw
  have ε := hε.trans f
  have hl := h D M a hm.le (q.trans hm.ge) d w f ε
  have hr := k M E hm.ge b (hm.le.trans p) w e ε g
  exact (hl.join hr).widen (fun i => le_of_eq (by ring))

theorem Path.shift (h : Path K l r F) (v : Axis → ℝ)
    (e : ∀ t ∈ Icc l r, ∀ i, G t i = F t i + v i) : Path K l r G := by
  intro D E a b c d w f g
  refine (h D E a b c d w f g).widen fun i => ?_
  rw [e E.h ⟨a.trans c,b⟩ i,e D.h ⟨a,c.trans b⟩ i]
  exact le_of_eq (by ring)

theorem line {v : Axis → ℝ} (h : Fare K l r v) :
    Path K l r (fun t i => t * v i) := by
  intro D E a b c d w f g
  exact (h D E a b c d w f g).widen (fun i => le_of_eq (by ring))

end Harbor
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
