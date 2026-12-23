import N18.Radial.ChartTinyArchSparse
import N18.Radial.ChartTinyDeltaCache

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Fleet
open TinyNative.Delta.Quick

theorem arcs_eq (n : ℕ) : Quick.arcs n = arcRow n := by
  rw [Quick.arcs]
  split
  · simp only [Quick.bank,Native.get_ofFn]
  exact rfl

theorem strip_eq (l : Corridor) : Quick.strip l = l.parcels := by
  simp only [Quick.strip,Corridor.parcels,arcs_eq,arcRow,List.map_map,Function.comp_def]

theorem precompute_eq (x : Desk) : Quick.precompute x = x.lanes.flatMap Corridor.parcels := by
  simp only [Quick.precompute,funext strip_eq]

theorem speeding_eq (x : Desk) (n m : ℕ) (z : Values) :
    Quick.speeding x n m z =
      (x.allowed && checkCharge x.paid && (Quick.prepare x x.paid).all Clip.ok &&
        optimize x.kernel ((Quick.retainedClips x n (Quick.prepare x x.paid)).map Clip.decode) m z) := by
  rw [Quick.speeding,precompute_eq]
  rfl

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
