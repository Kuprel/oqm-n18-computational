import N18.Radial.ChartLatitudeMeridianFrontValid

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
namespace Grid.Main
open Pole

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {ss : List Fence}
  {u : ℚ} {p w : Axis → ℚ} {v : Axis → ℝ} {zs : List Balance.Cell}

theorem measured (h : Setup g Q.T) (k : Prepared r Q) (hs : reaches u 0 ss = true)
    (ok : Valid Q g r w ss u v zs) (hp : ∀ i, v i ≤ (p i:ℝ)) :
    Charges (area Q w u v) (fun i => ((Front.step (coupon g p w) zs).1.get i:ℝ)) := by
  rw [front_step]
  obtain ⟨ps,eq,sub,hc⟩ := keep h k hs ok hp
  rw [eq]
  intro i
  refine Major.widen ?_ (Rat.cast_le.mpr (roll_le _ _ i))
  simp only [List.map_map,Rat.cast_list_sum,Function.comp_def]
  refine Major.list (S := fun z => active Q p w (patch Q.T z))
    (c := fun z : Plot => (bounded (make g r z) (Balance.ceiling (coupon g p w) (stamp g r z)) i : ℝ))
    ps ?_ ?_
  · intro z hz
    obtain ⟨hg,hn,hl⟩ := plots hs (sub hz)
    exact panel_bound h hg hn _ (fun _ hx =>
      ⟨hx.1,narrow h k hg hn hl hx.1 hx.2⟩) i
  intro x hx
  obtain ⟨z,hz,hx',_⟩ := hc x hx
  exact ⟨z,hz,hx',hx.2.trans (bill_mono hp x)⟩

end Grid.Main

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
