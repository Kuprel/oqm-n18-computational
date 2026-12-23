import N18.Radial.ChartMidMeridianLanternLoop
import N18.Radial.ChartLatitudeMeridianMintPaid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint.Sharing
open Pole Minted


variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {w v : Axis → ℚ}

theorem smaller (h : ∀ i, w i ≤ v i) (x : Table) :
    Q.residual (fun i => (v i:ℝ)) x ≤ Q.residual (fun i => (w i:ℝ)) x := by
  simp only [Scenario.residual,Tiny.debit]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (bill_mono (fun i => Rat.cast_le.mpr (h i)) x) Q.T.bias.1) _

theorem loosen (h : ∀ i, w i ≤ v i)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A) :
    Obstruction K (Q.residual (fun i => (v i:ℝ))) A := by
  refine ⟨ha.meas,ha.size,ha.mass,?_,fun x hx => (smaller h x).trans (ha.active x hx)⟩
  refine lt_of_le_of_lt ?_ ha.bad
  exact mul_le_mul_of_nonneg_left
    (integral_mono (Q.residual_int _).integrableOn (Q.residual_int _).integrableOn
      (smaller h)) (by norm_num)

theorem narrow {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {s : Route.State}
    (h : ∀ i, w i ≤ v i) (ok : Valid Q g r d v K A s) :
    Valid Q g r d w K A s := by
  refine ⟨ok.1,?_,ok.2.2⟩
  obtain ⟨ps,hp,hs,hc⟩ := ok.2.1
  exact ⟨ps,hp,hs,fun x hx => hc x ⟨hx.1,(smaller h x).trans hx.2⟩⟩

end Grid.Joint.Sharing

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
