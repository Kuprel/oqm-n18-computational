import N18.Radial.ChartTinyArchMainsail

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Arch.Tide.Mainsail
open Pole N18.Radial.TinyNative.Delta Quick Fleet
open Ribbon (Fan)
open First.Inland.Arch (window)
open Latitude.Dawn (Done)

variable (fan : Fan) (C : Belt) (tiers : ℚ → List Test)

/-- Try the stated depth interval, then its two halves. All three tests
use the original routes and the same preparation for the bias interval. -/
def refineScan (b : ℚ) (x : Ready) (bundle : PairedRates.Bundle) : ℚ → List ℚ → Bool
  | a, [] => decide (b ≤ a)
  | a, c::cs =>
    let m := (a+c)/2
    ((tiers c).any (run fan (C.slab a c) x bundle) ||
      ((tiers m).any (run fan (C.slab a m) x bundle) &&
       (tiers c).any (run fan (C.slab m c) x bundle))) &&
      refineScan b x bundle c cs

theorem expanded (b : ℚ) (x : Ready) (bundle : PairedRates.Bundle) {a : ℚ} {ss : List ℚ}
    (h : refineScan fan C tiers b x bundle a ss = true) :
    ∃ gs, scan fan C tiers b x bundle a gs = true := by
  induction ss generalizing a with
  | nil => exact ⟨[],h⟩
  | cons c cs ih =>
    rw [refineScan] at h
    obtain ⟨ok,tail⟩ := (Bool.and_eq_true ..).mp h
    obtain ⟨gs,go⟩ := ih tail
    rcases (Bool.or_eq_true ..).mp ok with all|parts
    · refine ⟨c::gs,?_⟩
      rw [scan,Bool.and_eq_true]
      exact ⟨all,go⟩
    · obtain ⟨l,r⟩ := (Bool.and_eq_true ..).mp parts
      refine ⟨(a+c)/2::c::gs,?_⟩
      rw [scan,scan,Bool.and_eq_true,Bool.and_eq_true]
      exact ⟨l,r,go⟩

def adaptive (i j a b : ℕ) (ss : List ℚ) :=
  let C := window i j false
  let x := prepare C
  decide (b ≤ 990000 ∧ j ≤ 60000) &&
    refineScan fan C tiers (1000000-(a:ℚ)) x (PairedRates.prepare x.x.desk.rates)
      (1000000-(b:ℚ)) ss

theorem adaptive_ok {i j a b : ℕ} {ss : List ℚ}
    (h : adaptive fan tiers i j a b ss = true) : Done a b i j := by
  unfold adaptive at h
  obtain ⟨bounds,test⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨gs,gs_ok⟩ := expanded fan _ tiers _ _ _ test
  exact lift fan tiers (ss := gs) ((Bool.and_eq_true ..).mpr ⟨bounds,gs_ok⟩)

end Chart.Tiny.Arch.Tide.Mainsail
end
end N18.Interpolation.LabelLaw.Ball
