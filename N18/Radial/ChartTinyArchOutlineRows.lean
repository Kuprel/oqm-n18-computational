import N18.Radial.ChartTinyArchOutline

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

def sailChecks (b : ℚ) (x : Desk) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
    (usable s.path && Sail.check y credit s.steps s.turns s.warm beta segments) && sailChecks b x s.stop ss

def sailed (a b : ℚ) (ss : List RunRow) := C.sailChecks credit beta segments b C.proto a ss


theorem sailChecks_eq (b : ℚ) (x : Desk) (a : ℚ) (ss : List RunRow) :
    C.sailChecks credit beta segments b x a ss = C.flagChecks credit beta segments b x a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons u us ih => simp only [sailChecks,flagChecks,Fleet.sail_check,ih]

theorem sailed_secured {C : Belt} {credit : Values} {beta : ℚ} {segments : List Rank.Segment}
    {a b : ℚ} {ss : List RunRow} (h : C.sailed credit beta segments a b ss = true) :
    Secured C.pole C.l C.u a b := by
  rw [sailed,sailChecks_eq] at h
  exact flagged_secured (C := C) (credit := credit) (beta := beta)
    (segments := segments) (a := a) (b := b) (ss := ss) h

end Belt
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
