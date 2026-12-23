import N18.Radial.ChartFirstInlandArch
import N18.Radial.ChartLatitudeScaleVerified

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Arch
open Tiny Tiny.Arch
open Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Pole N18.Radial.TinyNative.Delta



open Cap.FastCheck

def adjusted (v : Tiny.Arch.Range) (P : Route) (n m : ℕ) (z : Values) :=
  decide (0 < v.c₂) && usable P && TinyNative.Delta.Vary.process v.c₂ (desk v P) n m z


theorem adjusted_paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1)
    {v : Tiny.Arch.Range} {P : Route} {n m : ℕ} {z : Values} (h : adjusted v P n m z = true)
    (hc : bias p ∈ Icc (v.c₁:ℝ) v.c₂) (hb : t ∈ Icc (v.t₁:ℝ) v.t₂)
    (hi : v.pole = true ↔ 99/100 ≤ t) {E : Set Frame} (he : Shape E) :
    Offers.paid hp hq ht E := by
  obtain ⟨hr,h⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨hq',ok⟩ := (Bool.and_eq_true ..).mp hr
  let Q := Scenario.inner hp ht hq
  have hr : interpolation p ∈ Icc ((v.c₁/(3/50):ℚ):ℝ) ((v.c₂/(3/50):ℚ):ℝ) := by
    unfold bias at hc
    rw [interpolation]; push_cast
    constructor <;> linarith only [hc.1,hc.2]
  have upper : ∀ i j, Bank.both (interpolation p) highPairs i j ≤ actual (kernel v) i j :=
    bound_ok highPairs hr
  have hn := Bank.both_nn (parameter_bounds hp hq) ((Bool.and_eq_true _ _).mp high_check).1
  rw [desk_eq] at h
  obtain ⟨hs,hf⟩ := Tiny.Arch.Vary.verified (Q := Q) (v.setup hc hb) (prepared v hp hq ht hi) ok
    (fun i j => (hn i j).trans (upper i j)) ((demand_covariant hp hq).meas _) (of_decide_eq_true hq') hc.2 h
  exact by_trim_inner hp hq ht hs upper hf he

end Chart.First.Inland.Arch
end
end N18.Interpolation.LabelLaw.Ball
