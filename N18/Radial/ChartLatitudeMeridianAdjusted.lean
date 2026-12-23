import N18.Radial.ChartLatitudeMeridianPanelBound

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
theorem credit (P : Vane.Pane) (q : TinyNative.Delta.Row ℚ) (v : Meter.Grid) (i : Axis) :
    rat (v.get i) + max 0 (Shifted.mean P q i) ≤ rat ((Meridian.collect v P q).get i) := by
  let n := Meridian.portion P q i
  have hn : 0 ≤ n := le_max_left _ _
  have g (xs : List (Fin 22 × ℚ)) (a : Meter.Grid) :
      (xs.foldl (payKey P q) a).get i =
        a.get i + (xs.map fun k => if i.1 = k.1 then n else 0).sum := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih,payKey_get,List.map_cons,List.sum_cons,add_assoc]
  have h (xs : List (Fin 22 × ℚ)) :
      (if Envelope.height xs i.1 = 0 then 0 else n) ≤
        (xs.map fun k => if i.1 = k.1 then n else 0).sum := by
    induction xs with
    | nil => simp [Envelope.height]
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,Envelope.height]
      by_cases h : i.1 = x.1
      · rw [if_pos h,if_pos h.symm]
        have hn' : 0 ≤ (if Envelope.height xs i.1 = 0 then 0 else n) := by split <;> simp [hn]
        exact le_trans (b := n) (by split <;> simp [hn])
          (le_add_of_nonneg_right (hn'.trans ih))
      rw [if_neg h,if_neg (Ne.symm h),zero_add]
      exact ih
  rw [Meridian.collect,g,rat,rat,Int.cast_add,add_div]
  refine add_le_add le_rfl (le_trans ?_ (rat_mono (h P.e.caps)))
  split
  next e => simp [Shifted.mean,Shifted.radial,e,rat]
  refine max_le ?_ ?_
  · exact (show (0:ℚ) ≤ rat 0 by simp [rat]).trans (rat_mono hn)
  exact (le_up _).trans (rat_mono (le_max_right ..))


theorem extra_dock (A : Meridian.Sector) (v : Meter.Grid) (D : TinyNative.Key → TinyNative.Node)
    (p w : Axis → ℚ) (i : Axis) :
    rat (v.get i) + bounded A (spanAt D p w A) i ≤
      rat ((Dock.add D p w v A).get i) := by
  simp only [Dock.add]
  split
  next e => simp [bounded_eq,zero A e]
  exact credit _ _ _ _

def adjusted (zs : List Meridian.Sector) (p w : Axis → ℚ) :=
  Dock.sumGrid (TinyNative.stash Native.table).val p w zs

theorem adjusted_le (zs : List Meridian.Sector) (p w : Axis → ℚ) (i : Axis) :
    (zs.map fun a => bounded a (spanAt Native.table p w a) i).sum ≤
      (adjusted zs p w).get i := by
  have he : (TinyNative.Index.mk Quick.empty Quick.empty).get i = 0 := by
    simp only [TinyNative.Index.get,ite_self]
    exact empty_cell i
  rw [adjusted,Native.stash_eq,Dock.sumGrid,Native.get_eq]
  have t := Ledger.Linear.add_list (fun v : Meter.Grid => rat (v.get i))
    (fun a => bounded a (spanAt Native.table p w a) i)
    (Dock.add Native.table p w) (fun v a => extra_dock a v _ _ _ i)
    ⟨Quick.empty,Quick.empty⟩ zs
  simpa only [he,show rat 0 = 0 by simp [rat],zero_add] using t

theorem adjusted_mass {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates}
    {ss : List Fence} {u : ℚ} (h : Setup g Q.T) (k : Prepared r Q)
    (hs : reaches u 0 ss = true) (p w : Axis → ℚ) :
    Charges (active Q p w (window Q.T u))
      (fun i => ((adjusted ((panels ss).map (make g r)) p w).get i : ℝ)) := by
  intro i
  refine Major.widen ?_ (Rat.cast_le.mpr (adjusted_le _ _ _ i))
  simp only [List.map_map,Rat.cast_list_sum,Function.comp_def]
  refine Major.list (S := fun z => active Q p w (patch Q.T z))
    (c := fun z : Plot => (bounded (make g r z) (spanAt Native.table p w (make g r z)) i : ℝ))
    (panels ss) ?_ ?_
  · intro z hz
    obtain ⟨hg,hn,hl⟩ := plots hs hz
    exact panel_bound h hg hn _ (fun _ hx =>
      ⟨hx.1,thin h k hg hn hl hx.1 hx.2 (Meridian.slope (make g r z).band)⟩) i
  intro x hx
  obtain ⟨z,hz,hx'⟩ := cover Q.T hs hx.1
  exact ⟨z,hz,hx',hx.2⟩

end Grid

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
