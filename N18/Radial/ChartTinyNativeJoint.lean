import N18.Radial.ChartTinyNativePeak

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole

open Wing (Block Batch testShared changeScale exchange full capacity)

namespace FastCheck
open Pole.Native
open Cap.FastCheck (board)
open Wing.FastCheck (rawBlock arc value_eq swift_amounts swift_sweep amounts_eq sweep_eq)

theorem exchange_eq (w : Vector) (E : Block) :
    TinyNative.Ridge.exchange w (rawBlock E) = rawBlock (exchange w E) := by
  rw [TinyNative.Ridge.exchange,value_eq]
  rfl

theorem change_eq (w : Vector) (bs : List Batch) :
    TinyNative.Ridge.changeScale w (Wing.FastCheck.raw bs) =
      Wing.FastCheck.raw (changeScale w bs) := by
  simp only [TinyNative.Ridge.changeScale,Wing.FastCheck.raw,changeScale,List.map_map,
    Function.comp_def,exchange_eq]

theorem finishTest_eq (U : Cells) (p w c : Vector) (bs : List Batch) :
    TinyNative.Ridge.finishTest U p w c (Wing.FastCheck.raw bs) = testShared U p w c bs := by
  simp only [TinyNative.Ridge.finishTest,change_eq,swift_amounts,amounts_eq,Pole.Native.prices_eq,
    testShared,Wing.joint,Pole.cache_eq]
  simp only [Wing.FastCheck.raw,List.all_map,Function.comp_def,Wing.FastCheck.verify_eq]

def evaluate (D : Ball.Data) (ps : List Patch) (l u : ℚ) (J : Job) :=
  full J.Γ && TinyNative.Ridge.check Pole.Native.table (lowPairs.map (Pole.Native.entry true))
    (ps.map (Pole.Native.entry false)) l u (guide J.G) (book Records.polar) (book D)
    (Ring.all.map (arc J.Γ)) tariff capacity J.p J.w J.n

theorem checked {D : Ball.Data} {ps : List Patch} {l u : ℚ} {J : Job}
    (h : evaluate D ps l u J = true) :
    TinyNative.Wing.allowed Pole.Native.table (board ps l u) = true ∧
      validate D (board ps l u) J = true := by
  rw [evaluate,TinyNative.Ridge.check] at h
  simp only [stash_eq,build_eq,swift_sweep,sweep_eq,finishTest_eq,Bool.and_eq_true] at h
  exact ⟨h.2.1,(Bool.and_eq_true ..).mpr ⟨h.1,h.2.2⟩⟩

end FastCheck

end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
