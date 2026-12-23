import N18.Radial.ChartTinyArchShorePaid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Range
open Cap.FastCheck

def shore (v : Range) (κ : ℚ) (credit : Values) (beta : Values) (ss : List Rank.Segment) (P : Route) (n m : ℕ) (z : Values) :=
  usable P && Berth.shoreCheck κ (v.wind P) credit n m z beta ss


theorem shore_paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200) (ht : t ∈ Icc (0:ℝ) 1)
    {κ : ℚ} {v : Range} {P : Route} {n m : ℕ} {z credit : Values} {beta : Values} {ss : List Rank.Segment} (h : v.shore κ credit beta ss P n m z = true)
    (hc : bias p ∈ Icc (v.c₁:ℝ) v.c₂) (hb : t ∈ Icc (v.t₁:ℝ) v.t₂)
    (hi : v.pole = true ↔ 99/100 ≤ t) {E : Set Frame} (he : Shape E) :
    Bridge.paid hp hq ht E := by
  obtain ⟨ok,h⟩ := (Bool.and_eq_true ..).mp h
  let Q := Scenario.outer hp ht hq
  have hr : Bridge.t p ∈ Icc ((v.c₁/(7/100):ℚ):ℝ) ((v.c₂/(7/100):ℚ):ℝ) := by
    unfold bias at hc
    rw [Bridge.t]; push_cast
    constructor <;> linarith only [hc.1,hc.2]
  have upper : ∀ i j, Arch.Orbit.averaged (Bank.both (Bridge.t p) outerPairs) i j ≤ actual v.spinKernel i j :=
    Arch.Orbit.bound_ok outerPairs hr
  have hn := Bank.both_nn (Bridge.bounds hp hq) ((Bool.and_eq_true _ _).mp outer_check).1
  rw [wind_eq] at h
  have hf := Berth.shore_ok (Q := Q) (v.setup hc hb) (v.prepared hp hq ht hi) ok
    hn ((Bridge.needed_covariant hp hq).meas _) (Directed.bound_ok outerPairs hr)
    (bound_ok outerPairs hr) upper h
  exact by_trim_outer hp hq ht (fun _ _ => add_comm _ _) (fun _ _ => le_rfl) hf he

end Range

namespace Belt
variable (C : Belt) (κ : ℚ) (credit : Values) (beta : Values) (segments : List Rank.Segment)

def shoreRow (a : ℚ) (s : RunRow) :=
  usable s.path && Berth.shoreCheck κ (C.windAt a s) credit s.steps s.turns s.warm beta segments

theorem shoreRow_eq (a : ℚ) (s : RunRow) :
    C.shoreRow κ credit beta segments a s = (C.slab a s.stop).shore κ credit beta segments s.path s.steps s.turns s.warm := rfl

end Belt

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
