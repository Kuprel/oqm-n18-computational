import N18.Radial.ChartFirstInlandCrossRows
import N18.Radial.ChartFirstInlandTwinWind

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Crosswind
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Tiny.Cap.FastCheck
open Inland.Arch (window)
open TinyNative.Delta.Quick

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def cache (C : Belt) :=
  let v := C.slab 0 0
  TinyNative.Twin.combined Native.table (lowPairs.map (Pole.Native.entry true))
    (highPairs.map (Pole.Native.entry false)) (v.c₁/(3/50)) (v.c₂/(3/50))
    Pole.tariff Wing.capacity v.baseFrame (Inland.Arch.books v) (corridors (fun _ => []))

theorem cache_fst (C : Belt) : (cache C).1 = prototype C := by
  simp only [cache,prototype,wind,TinyNative.Thin.wind_eq,← TinyNative.Twin.wind_eq,
    TinyNative.Twin.wind]

theorem cache_low (C : Belt) : (cache C).2.low.read = OrbitPair.edge C.l := by
  rw [← Credit.left_eq C]
  simp only [cache,TinyNative.Twin.combined,TinyNative.Twin.plot,TinyNative.Twin.low,
    HalfPair.split,TinyNative.Thin.arc_eq,Native.stash_eq]
  all_goals rfl

theorem cache_high (C : Belt) : (cache C).2.high.read = OrbitPair.edge C.u := by
  rw [← Credit.right_eq C]
  simp only [cache,TinyNative.Twin.combined,TinyNative.Twin.plot,TinyNative.Twin.high,
    HalfPair.split,TinyNative.Thin.arc_eq,Native.stash_eq]
  all_goals rfl

end Chart.First.Inland.Crosswind
end
end N18.Interpolation.LabelLaw.Ball
