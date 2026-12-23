import N18.Radial.ChartTinyArchRapid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


/-- Rows share the kernel, response polynomials, and source flag on
one bias interval. The row coordinate is one million times (1−t). -/
structure Belt where
  l : ℚ
  u : ℚ
  pole : Bool

structure RunRow where
  stop : ℚ
  path : Route
  steps : ℕ
  turns : ℕ
  warm : Values

def tiltAt (x : ℚ) := 1 - x/1000000

namespace Belt
variable (C : Belt)

def slab (a b : ℚ) : Range := ⟨C.l,C.u,tiltAt b,tiltAt a,C.pole⟩

def proto := (C.slab 0 0).desk (fun _ => [])

def desk (a : ℚ) (s : RunRow) := { C.proto with
  frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }

def accept (a : ℚ) (s : RunRow) :=
  usable s.path && Quick.check (C.desk a s) s.steps s.turns s.warm

theorem accept_eq (a : ℚ) (s : RunRow) :
    C.accept a s = (C.slab a s.stop).quick s.path s.steps s.turns s.warm := rfl

def checks (b : ℚ) (x : Desk) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
    (usable s.path && Quick.check y s.steps s.turns s.warm) && checks b x s.stop ss

def check (a b : ℚ) (ss : List RunRow) := C.checks b C.proto a ss

theorem hit {a b : ℚ} {ss : List RunRow} (h : C.check a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ t s, C.accept t s = true ∧ x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    change (C.accept a s && C.check s.stop b ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · exact ⟨a,s,v,hx.1.le,e⟩
    exact ih g ⟨e,hx.2⟩

end Belt

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
