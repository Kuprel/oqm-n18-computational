import N18.Radial.ChartLatitudeMeridianNarrow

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
namespace Grid
open Pole Arch.Fleet TinyNative.Delta.Quick

theorem roll_le (zs : List Balance.Cell) (a : Balance.Pair) (i : Axis) :
    (zs.map fun z => bounded z.info (Balance.ceiling a z) i).sum ≤
      (Balance.sumGrid a zs).get i := by
  have he : (TinyNative.Index.mk Quick.empty Quick.empty).get i = 0 := by
    simp only [TinyNative.Index.get,ite_self]
    exact empty_cell i
  rw [Balance.sumGrid,Native.get_eq]
  have t := Ledger.Linear.add_list (fun v : Meter.Grid => rat (v.get i))
    (fun z : Balance.Cell => bounded z.info (Balance.ceiling a z) i)
    (Balance.add a) (fun v z => extra_charge z v a i)
    ⟨Quick.empty,Quick.empty⟩ zs
  simpa only [he,show rat 0 = 0 by simp [rat],zero_add] using t

theorem roll_mass {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates}
    {ss : List Fence} {u : ℚ} (h : Setup g Q.T) (k : Prepared r Q)
    (hs : reaches u 0 ss = true) (p w : Axis → ℚ) :
    Charges (active Q p w (window Q.T u))
      (fun i => ((Balance.sumGrid (coupon g p w) ((panels ss).map (stamp g r))).get i : ℝ)) := by
  intro i
  refine Major.widen ?_ (Rat.cast_le.mpr (roll_le _ _ i))
  simp only [List.map_map,Rat.cast_list_sum,Function.comp_def]
  refine Major.list (S := fun z => active Q p w (patch Q.T z))
    (c := fun z : Plot => (bounded (make g r z) (Balance.ceiling (coupon g p w) (stamp g r z)) i : ℝ))
    (panels ss) ?_ ?_
  · intro z hz
    obtain ⟨hg,hn,hl⟩ := plots hs hz
    exact panel_bound h hg hn _ (fun _ hx =>
      ⟨hx.1,narrow h k hg hn hl hx.1 hx.2⟩) i
  intro x hx
  obtain ⟨z,hz,hx'⟩ := cover Q.T hs hx.1
  exact ⟨z,hz,hx',hx.2⟩

end Grid

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
