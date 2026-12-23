import N18.Radial.ChartLatitudeMeridianJournal
import N18.Radial.ChartLatitudeMeridianCycle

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
open Pole

def freeze (b : Book) : Journal.Book := ⟨b.main,b.aside⟩

theorem build_eq (g : Base) (r : TinyNative.Delta.Rates) (d : Plan) :
    Journal.build Native.table g r d.ss (tracks d.leg) = freeze (bookFor g r d) := by
  simp only [Journal.build,freeze,bookFor,panels,List.map_flatMap,List.map_map,
    Function.comp_def,Quick.arcRow]
  rfl

theorem settle_eq (U : TinyNative.Cells) (b : Book) (w m : Axis → ℚ) :
    Journal.settle Native.table Pole.tariff U (freeze b) w m = settle U b w m := by
  simp only [settle,demand,Native.stash_eq]
  rfl

theorem loop_eq (U : TinyNative.Cells) (b : Book) (w : Axis → ℚ) (n : ℕ) :
    Journal.loop Native.table Pole.tariff Wing.capacity U (freeze b) w n =
      budgetLoop U b w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Journal.loop,budgetLoop,ih,settle_eq]
    rfl

def verified (U : TinyNative.Cells) (g : Base) (r : TinyNative.Delta.Rates)
    (d : Plan) (w : Axis → ℚ) (n : ℕ) :=
  let D := (TinyNative.stash Native.table).val
  let b := Journal.build D g r d.ss (tracks d.leg)
  Journal.accept D (TinyNative.stash Pole.tariff).val (TinyNative.stash Wing.capacity).val
    U b (TinyNative.tabulate w).get n

theorem verified_eq (U : TinyNative.Cells) (g : Base) (r : TinyNative.Delta.Rates)
    (d : Plan) (w : Axis → ℚ) (n : ℕ) : verified U g r d w n = passes U g r d w n := by
  have hw : (TinyNative.tabulate w).get = w := funext (Native.get_eq w)
  simp only [verified,passes,Native.stash_eq,hw,Journal.accept,build_eq,loop_eq,cleared]
  rfl

end Grid

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
