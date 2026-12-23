import N18.Radial.ChartTinyArchTidal

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Belt

variable (C : Belt) (credit : Values) (beta : ℚ) (segments : List Rank.Segment)

def tideChecks (b : ℚ) (x : Desk) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
    (usable s.path && Tide.check y credit s.steps s.turns s.warm beta segments) && tideChecks b x s.stop ss

def tided (a b : ℚ) (ss : List RunRow) := C.tideChecks credit beta segments b C.proto a ss


theorem tideChecks_eq (b : ℚ) (x : Desk) (a : ℚ) (ss : List RunRow) :
    C.tideChecks credit beta segments b x a ss = C.sailChecks credit beta segments b x a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons u us ih => simp only [tideChecks,sailChecks,Fleet.tide_check,ih]

theorem tided_secured {C : Belt} {credit : Values} {beta : ℚ} {segments : List Rank.Segment}
    {a b : ℚ} {ss : List RunRow} (h : C.tided credit beta segments a b ss = true) :
    Secured C.pole C.l C.u a b := by
  rw [tided,tideChecks_eq] at h
  exact sailed_secured (C := C) (credit := credit) (beta := beta)
    (segments := segments) (a := a) (b := b) (ss := ss) h

end Belt
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
