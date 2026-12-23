import N18.Radial.ChartTinyArchPierRows
import N18.Radial.ChartTinyDeltaJet
import N18.Radial.ChartFirstInlandQuotesProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace JetCheck
open Quick

theorem check_eq (κ : ℚ) (x : TinyNative.Delta.Directed.Wind) (a : Values) (j n : ℕ)
    (qs : List Prism.Profile) : Jet.check κ x a j n qs = Pier.check κ x a j n qs := by
  simp only [Jet.check,Pier.check,Jet.rows,Pier.rows,Jet.retain,Pier.retain,Quotes.toll_eq]

end JetCheck

namespace Belt
variable (C : Belt) (κ : ℚ) (credit : Values) (qs : List Prism.Profile)

def jetChecks (b : ℚ) (x : Directed.Wind) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && Jet.check κ y credit s.steps s.turns qs) && jetChecks b x s.stop ss

def jetRows (a b : ℚ) (ss : List RunRow) := C.jetChecks κ credit qs b C.vaneProto a ss

theorem jetChecks_eq (b : ℚ) (x : Directed.Wind) (a : ℚ) (ss : List RunRow) :
    C.jetChecks κ credit qs b x a ss = C.pierChecks κ credit qs b x a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih => simp only [jetChecks,pierChecks,JetCheck.check_eq,ih]

end Belt

theorem Belt.jetRows_secured {C : Belt} {κ : ℚ} {credit : Values} {qs : List Prism.Profile} {a b : ℚ} {ss : List RunRow} (h : C.jetRows κ credit qs a b ss = true) :
    Secured C.pole C.l C.u a b := by
  apply Belt.pierRows_secured (ss := ss) (κ := κ) (credit := credit) (qs := qs)
  simpa only [Belt.jetRows,Belt.pierRows,Belt.jetChecks_eq] using h

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
