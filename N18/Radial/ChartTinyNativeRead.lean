import N18.Radial.ChartTinyNativeSlopes
import N18.Radial.ChartTinyNativeMemo

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole.Native

theorem get_ofFn {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n) :
    (_root_.Vector.ofFn f).get i = f i :=
  _root_.Vector.getElem_ofFn i.isLt

theorem get_eq {α : Type} (f : Axis → α) (i : Axis) :
    (TinyNative.tabulate f).get i = f i := by
  rcases i with ⟨k,b,j⟩
  cases b <;> simp [TinyNative.tabulate,TinyNative.Index.get,get_ofFn]

theorem matrix_cached (ps : List TinyNative.Patch) :
    (TinyNative.matrixCache ps).read = (TinyNative.matrix ps).val := by
  funext i j
  simp [TinyNative.Index.read,TinyNative.matrixCache,get_eq,TinyNative.pack,
    TinyNative.matrix,cache_eq,stash_eq,get_ofFn]

def run (p : Ball.Data) (step : ℚ) (b : Bool) (ps : List Patch) (L : Run) :=
  TinyNative.run table (L.zones.map span) (book p) step
    (ps.map (entry b)) tariff L.prices L.rounds

theorem run_eq (p : Ball.Data) (step : ℚ) (b : Bool) (ps : List Patch) (L : Run) :
    run p step b ps L = certify p step (kernel b ps) L := by
  rw [← check_eq_certify,run,check,TinyNative.run,TinyNative.certify]
  simp only [matrix_cached]

end Pole.Native

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
