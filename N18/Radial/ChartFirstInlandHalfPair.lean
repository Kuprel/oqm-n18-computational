import N18.Radial.ChartFirstInlandThinProof
import N18.Radial.ChartFirstInlandOrbitPair

namespace N18.Radial.TinyNative.Thin

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_eq)

theorem orbitHull (U V : Cells) (l u : ℚ) :
    hull (Delta.Orbit.clip U V l l) (Delta.Orbit.clip U V u u) = Delta.Orbit.clip U V l u := by
  simp only [hull,half_eq,Delta.Orbit.clip]
  apply congrArg tabulate
  funext i
  apply congrArg tabulate
  funext j
  simp only [Index.read,get_eq,max_self]
  rfl

end N18.Radial.TinyNative.Thin

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.HalfPair
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta


open Tiny.Cap.FastCheck
open Inland.Arch (window)
open N18.Radial.TinyNative.Delta.Quick


/-- The sign-averaged kernel is indifferent to both signs. Compute only
the two endpoint matrices on unsigned indices and recover the common
matrix by entrywise maximization. -/
def split (C : Belt) :=
  let d := TinyNative.stash (TinyNative.stash Native.table).val
  let base := lowPairs.map (Pole.Native.entry true)
  let top := highPairs.map (Pole.Native.entry false)
  let m := TinyNative.matrixCache (base.map (TinyNative.Entry.patch d.val))
  let n := TinyNative.matrixCache (top.map (TinyNative.Entry.patch d.val))
  let l := C.l / (3/50)
  let u := C.u / (3/50)
  let lo := TinyNative.Thin.arc m.read n.read l l
  let hi := TinyNative.Thin.arc m.read n.read u u
  Paired.Bounds.mk (TinyNative.Thin.hull lo hi) lo hi

theorem split_eq (C : Belt) : split C = OrbitPair.split C := by
  simp only [split,OrbitPair.split,TinyNative.Thin.arc_eq,TinyNative.Thin.orbitHull]

def fast (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  let C := window i j polar
  let r := split C
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    Propel.run C (1000000-(a:ℚ)) (Propel.install C r.full)
      (Propel.install ⟨C.l,C.l,true⟩ r.low)
      (Propel.install ⟨C.u,C.u,true⟩ r.high) (1000000-(b:ℚ)) ss

theorem fastLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : fast i j a b polar ss = true) : Latitude.Dawn.Done a b i j := by
  apply OrbitPair.fastLift (polar := polar) (ss := ss)
  simpa only [fast,split_eq,OrbitPair.fast] using h

end Chart.First.Inland.HalfPair
end
end N18.Interpolation.LabelLaw.Ball
