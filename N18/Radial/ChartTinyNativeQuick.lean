import N18.Radial.ChartTinyNativeDecision
import N18.Radial.ChartTinyNativeSwift

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


namespace FastCheck
open Pole.Native

theorem swift_stock (c : Vector) (bs : List (List TinyNative.Wing.Block)) :
    TinyNative.Swift.stock c bs = TinyNative.Wing.stock c bs := by
  unfold TinyNative.Swift.stock TinyNative.Wing.stock
  simp only [TinyNative.Swift.capacity,get_ofFn,TinyNative.cap,stash_eq]

theorem swift_sweep (U : Cells) (t c : Vector) (n : ℕ) (bs : List (List TinyNative.Wing.Block)) :
    TinyNative.Swift.sweep t U c n bs = TinyNative.Wing.sweep t U c n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => rw [TinyNative.Swift.sweep,TinyNative.Wing.sweep,swift_stock,ih]

theorem swift_amounts (c p : Vector) (bs : List (List TinyNative.Wing.Block)) :
    TinyNative.Swift.amounts c p bs = TinyNative.Wing.amounts c p bs := by
  unfold TinyNative.Swift.amounts TinyNative.Wing.amounts
  simp only [TinyNative.Swift.total,get_ofFn,TinyNative.Wing.total,TinyNative.Cap.lump,
    TinyNative.Wing.weights,stash_eq,List.map_map,Function.comp_def,TinyNative.Swift.score]

def quick (D : Ball.Data) (ps : List Patch) (l u : ℚ) (J : Job) :=
  full J.Γ && TinyNative.Swift.check Pole.Native.table (lowPairs.map (Pole.Native.entry true))
    (ps.map (Pole.Native.entry false)) l u (guide J.G) (book Records.polar) (book D)
    (Ring.all.map (arc J.Γ)) tariff capacity J.p J.n

theorem quick_eq (D : Ball.Data) (ps : List Patch) (l u : ℚ) (J : Job) :
    quick D ps l u J = evaluate D ps l u J := by
  simp only [quick,evaluate,TinyNative.Swift.check,TinyNative.Wing.check,
    TinyNative.Swift.finishTest,TinyNative.Wing.finishTest,swift_sweep,swift_amounts]

end FastCheck

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
