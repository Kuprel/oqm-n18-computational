import N18.Radial.ChartTinyDeltaCurrentProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Belt
variable (C : Belt) (credit : Values) (beta : Values) (segments : List Rank.Segment)

def currentChecks (b : ℚ) (x : Directed.Wind) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && Current.check y credit s.steps s.turns s.warm beta segments) &&
      currentChecks b x s.stop ss

def currentRows (a b : ℚ) (ss : List RunRow) :=
  C.currentChecks credit beta segments b C.vaneProto a ss

theorem current_eq (b : ℚ) (x : Directed.Wind) (a : ℚ) (ss : List RunRow) :
    C.currentChecks credit beta segments b x a ss =
      C.vaneRowChecks credit beta segments b x a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih =>
    simp only [currentChecks,vaneRowChecks,Current.check_eq,Directed.check,ih]

end Belt

theorem Belt.currentRows_secured {C : Belt} {credit : Values} {beta : Values}
    {segments : List Rank.Segment} {a b : ℚ} {ss : List RunRow}
    (h : C.currentRows credit beta segments a b ss = true) :
    Secured C.pole C.l C.u a b := by
  rw [Belt.currentRows,Belt.current_eq] at h
  exact Belt.vaneRows_secured h
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
