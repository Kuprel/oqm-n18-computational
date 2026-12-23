import N18.Radial.ChartTinyArchSpeed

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

def fast (v : Range) (P : Route) (n m : ℕ) (z : Values) :=
  usable P && Quick.speeding (v.desk P) n m z


theorem fast_paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200) (ht : t ∈ Icc (0:ℝ) 1)
    {v : Range} {P : Route} {n m : ℕ} {z : Values} (h : v.fast P n m z = true)
    (hc : bias p ∈ Icc (v.c₁:ℝ) v.c₂) (hb : t ∈ Icc (v.t₁:ℝ) v.t₂)
    (hi : v.pole = true ↔ 99/100 ≤ t) {E : Set Frame} (he : Shape E) :
    Bridge.paid hp hq ht E := by
  obtain ⟨ok,h⟩ := (Bool.and_eq_true ..).mp h
  let Q := Scenario.outer hp ht hq
  have hr : Bridge.t p ∈ Icc ((v.c₁/(7/100):ℚ):ℝ) ((v.c₂/(7/100):ℚ):ℝ) := by
    unfold bias at hc
    rw [Bridge.t]; push_cast
    constructor <;> linarith only [hc.1,hc.2]
  have upper : ∀ i j, Bank.both (Bridge.t p) outerPairs i j ≤ actual v.kernel i j :=
    bound_ok outerPairs hr
  have hn := Bank.both_nn (Bridge.bounds hp hq) ((Bool.and_eq_true _ _).mp outer_check).1
  rw [desk_eq] at h
  obtain ⟨hs,hf⟩ := Fleet.speed_verify (Q := Q) (v.setup hc hb) (v.prepared hp hq ht hi) ok
    (fun i j => (hn i j).trans (upper i j)) ((Bridge.needed_covariant hp hq).meas _) h
  exact by_trim_outer hp hq ht hs upper hf he

end Range

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
