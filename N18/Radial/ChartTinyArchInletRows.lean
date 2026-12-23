import N18.Radial.ChartTinyArchCloudRows
import N18.Radial.ChartTinyDeltaInletProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Belt
variable (C : Belt) (κ : ℚ) (credit : Values) (qs : List Prism.Profile)

def inletChecks (b : ℚ) (x : Directed.Wind) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && Inlet.check κ y credit s.steps s.turns qs) && inletChecks b x s.stop ss

def inletRows (a b : ℚ) (ss : List RunRow) := C.inletChecks κ credit qs b C.vaneProto a ss


theorem inletChecks_eq (b : ℚ) (x : Directed.Wind) (a : ℚ) (ss : List RunRow) :
    C.inletChecks κ credit qs b x a ss = C.cloudChecks κ credit qs b x a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons t ts ih =>
    rw [inletChecks,cloudChecks]
    simp only [Inlet.check_eq,ih]

end Belt

theorem Belt.inletRows_secured {C : Belt} {κ : ℚ} {credit : Values} {qs : List Prism.Profile}
    {a b : ℚ} {ss : List RunRow} (h : C.inletRows κ credit qs a b ss = true) :
    Secured C.pole C.l C.u a b := by
  rw [Belt.inletRows,Belt.inletChecks_eq] at h
  exact Belt.cloudRows_secured (C := C) (κ := κ) (credit := credit) (qs := qs) (ss := ss) h


end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
