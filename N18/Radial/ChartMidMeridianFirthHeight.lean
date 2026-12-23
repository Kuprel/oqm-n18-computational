import N18.Radial.ChartMidMeridianConiferRun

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
namespace Grid.Joint.Firth
open Pole Minted Lantern



variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}

def below (v : ℚ) (zs : List Balance.Cell) :=
  zs.all fun z => decide (z.info.band.high ≤ v)

theorem height {v : ℚ} {s : Route.State}
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (ok : Valid Q g r d w K A s) (hv : 0 ≤ v) (hc : below v s.main = true) :
    ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ v := by
  intro x hx hi hp
  rcases le_or_gt (Q.T.xi x.1.1) 0 with h|h
  · exact h.trans (Rat.cast_nonneg.mpr hv)
  obtain ⟨ps,eq,sub,cover⟩ := ok.2.1
  obtain ⟨z,hz,ha,_⟩ := cover x ⟨⟨hp,hi,h,hu x hx hi hp⟩,ha.active x hx⟩
  rw [eq,below,List.all_map] at hc
  have hu' : z.u ≤ v := of_decide_eq_true (List.all_eq_true.mp hc z hz)
  have hy : z.b.ring.y Q.T x.1.1 ≤ z.u := ha.1.1.2.1.2
  have ez : z.b.ring = root := by
    obtain ⟨u,_,hh⟩ := List.mem_flatMap.mp (sub hz)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hh
    rfl
  rw [ez,root_height] at hy
  exact hy.trans (Rat.cast_le.mpr hu')

end Grid.Joint.Firth
end LatitudeBand
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
