import N18.Radial.ChartFirstInlandPropel
import N18.Radial.ChartTinyDeltaPaired

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Propel
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta


open Inland.Arch (window)

def split (C : Belt) :=
  Paired.trio (TinyNative.stash Native.table).val
    (lowPairs.map (Pole.Native.entry true))
    (highPairs.map (Pole.Native.entry false)) (C.l/(3/50)) (C.u/(3/50))

def install (C : Belt) (m : TinyNative.Index (TinyNative.Index ℚ)) :=
  let v := C.slab 0 0
  Desk.mk (TinyNative.stash Native.table).val m.read (TinyNative.stash Pole.tariff).val
    (TinyNative.stash Wing.capacity).val v.baseFrame (Inland.Arch.books v)
    (corridors fun _ => [])

def allThree (C : Belt) :=
  let r := split C
  (install C r.full,install ⟨C.l,C.l,true⟩ r.low,install ⟨C.u,C.u,true⟩ r.high)

def fast (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  let C := window i j polar
  let y := allThree C
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    run C (1000000-(a:ℚ)) y.1 y.2.1 y.2.2 (1000000-(b:ℚ)) ss

theorem fastLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : fast i j a b polar ss = true) : Latitude.Dawn.Done a b i j :=
  decideRowsLift (polar := polar) (ss := ss) h

end Chart.First.Inland.Propel
end
end N18.Interpolation.LabelLaw.Ball
