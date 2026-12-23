import N18.Radial.ChartLatitudeMeridianExtra
import N18.Radial.ChartLatitudeFluxComputed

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

def make (g : Base) (r : TinyNative.Delta.Rates) (z : Plot) : Meridian.Sector :=
  ⟨prepare g r z.b z.l z.u,positionAt g z.b z.l z.u,(directions z.b).a,g.ik⟩

def demand (zs : List Meridian.Sector) (p w : Axis → ℚ) :=
  sumGrid (TinyNative.stash Native.table).val p w zs

theorem demand_le (zs : List Meridian.Sector) (p w : Axis → ℚ) (i : Axis) :
    (zs.map fun a => unitCost a (spanAt Native.table p w a) i).sum ≤
      (demand zs p w).get i := by
  have he : (TinyNative.Index.mk Quick.empty Quick.empty).get i = 0 := by
    simp only [TinyNative.Index.get,ite_self]
    exact empty_cell i
  rw [demand,Native.stash_eq,sumGrid,Native.get_eq]
  have t := Ledger.Linear.add_list (fun v : Meter.Grid => rat (v.get i))
    (fun a => unitCost a (spanAt Native.table p w a) i)
    (Meridian.add Native.table p w) (fun v a => extra a v _ _ _ i)
    ⟨Quick.empty,Quick.empty⟩ zs
  simpa only [he,show rat 0 = 0 by simp [rat],zero_add] using t

theorem mass {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates}
    {ss : List Fence} {u : ℚ} (h : Setup g Q.T) (k : Prepared r Q)
    (hs : reaches u 0 ss = true) (p w : Axis → ℚ) :
    Charges (active Q p w (window Q.T u))
      (fun i => ((demand ((panels ss).map (make g r)) p w).get i : ℝ)) := by
  intro i
  refine Major.widen ?_ (Rat.cast_le.mpr (demand_le _ _ _ i))
  simp only [List.map_map,Rat.cast_list_sum,Function.comp_def]
  refine Major.list (S := fun z => active Q p w (patch Q.T z))
    (c := fun z : Plot => (unitCost (make g r z) (spanAt Native.table p w (make g r z)) i : ℝ))
    (panels ss) ?_ ?_
  · intro z hz
    obtain ⟨hg,hn,hl⟩ := plots hs hz
    exact charges h k hg hn hl p w (Meridian.slope (make g r z).band) i
  intro x hx
  obtain ⟨z,hz,hx'⟩ := cover Q.T hs hx.1
  exact ⟨z,hz,hx',hx.2⟩

end Grid

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
