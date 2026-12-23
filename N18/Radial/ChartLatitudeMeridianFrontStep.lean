import N18.Radial.ChartLatitudeMeridianFront
import N18.Radial.ChartLatitudeMeridianRounded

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
open Pole Quick

theorem post_fold (a : Balance.Pair) (zs : List Balance.Cell) (v : Meter.Grid) :
    (((Front.keep a zs).map (Front.priced a)).foldl Front.post v) =
      (Front.keep a zs).foldl (Balance.add a) v := by
  unfold Front.keep
  induction zs generalizing v with
  | nil => rfl
  | cons z zs ih =>
    rw [List.filter_cons]
    split
    · next e =>
      have hl : z.info.band.low < Balance.ceiling a z := of_decide_eq_true e
      have he : Front.post v (Front.priced a z) = Balance.add a v z := by
        simp only [Balance.add,if_neg hl.not_ge]
        rfl
      rw [List.map_cons,List.foldl_cons,List.foldl_cons,he,ih]
    exact ih v

theorem front_step (a : Balance.Pair) (zs : List Balance.Cell) :
    Front.step a zs = (Balance.sumGrid a (Front.keep a zs),Front.keep a zs) := by
  have h : (zs.filterMap fun z =>
      let t := Front.priced a z
      if Front.active t then some t else none) = (Front.keep a zs).map (Front.priced a) := by
    unfold Front.keep
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.filterMap_cons,List.filter_cons,ih]
      by_cases e : Front.active (Front.priced a z) = true <;> simp only [e,if_true,if_false,Bool.false_eq_true,List.map_cons]
  unfold Front.step
  dsimp only
  rw [h,post_fold,List.map_map]
  have hs : Prod.fst ∘ Front.priced a = id := rfl
  rw [hs,List.map_id]
  rfl

end Grid.Main
end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
