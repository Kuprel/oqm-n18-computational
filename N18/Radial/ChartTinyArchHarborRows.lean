import N18.Radial.ChartTinyArchHarbor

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

def harborChecks (b : ℚ) (x : Desk) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
    (usable s.path && Harbor.priced y credit s.steps s.turns s.warm beta segments) && harborChecks b x s.stop ss

def priced (a b : ℚ) (ss : List RunRow) := C.harborChecks credit beta segments b C.proto a ss


theorem harborChecks_eq (b : ℚ) (x : Desk) (a : ℚ) (ss : List RunRow) :
    C.harborChecks credit beta segments b x a ss = C.reducedRowChecks credit beta segments b x a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons u us ih => simp only [harborChecks,reducedRowChecks,Fleet.harbor_priced,ih]

def coastChecks (b : ℚ) (x : Desk) (w : Paired.Bounds) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
    (usable s.path && (decide (0 ≤ C.l ∧ C.u ≤ 7/100) &&
      Harbor.paired y w.low.read w.high.read credit s.steps s.turns s.warm)) && coastChecks b x w s.stop ss

def coupled (a b : ℚ) (ss : List RunRow) :=
  let v := C.slab 0 0
  let w := v.trio
  C.coastChecks credit b (v.pairDesk w (fun _ => [])) w a ss


theorem coastChecks_eq (b : ℚ) (x : Desk) (w : Paired.Bounds) (a : ℚ) (ss : List RunRow) :
    C.coastChecks credit b x w a ss = C.pairChecks credit b x w a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons u us ih => simp only [coastChecks,pairChecks,Fleet.harbor_paired,ih]

theorem priced_secured {C : Belt} {credit : Values} {beta : ℚ} {segments : List Rank.Segment}
    {a b : ℚ} {ss : List RunRow} (h : C.priced credit beta segments a b ss = true) :
    Secured C.pole C.l C.u a b := by
  rw [priced,harborChecks_eq] at h
  exact coveredReduced_secured (C := C) (credit := credit) (beta := beta)
    (segments := segments) (a := a) (b := b) (ss := ss) h

theorem coupled_secured {C : Belt} {credit : Values} {a b : ℚ} {ss : List RunRow}
    (h : C.coupled credit a b ss = true) :
    Secured C.pole C.l C.u a b := by
  simp only [coupled,coastChecks_eq] at h
  exact byPairs_secured (C := C) (credit := credit) (a := a) (b := b) (ss := ss) h

end Belt
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
