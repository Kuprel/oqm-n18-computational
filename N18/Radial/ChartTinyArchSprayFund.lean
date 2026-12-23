import N18.Radial.ChartTinyArchSprayPaid
import N18.Radial.ChartTinyArchBayFund

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace SprayCheck
open Cap.FastCheck Threshold
set_option maxRecDepth 6000
set_option maxHeartbeats 550000

def found (v : Range) (route : Plan) (credit : Values) (qs : List Prism.Profile)
    (P : Route) (n m : ℕ) :=
  usable P && check route (Bay.wind v P) credit n m qs

theorem paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1)
    {route : Plan} {v : Range} {P : Route} {n m : ℕ} {credit : Values}
    {qs : List Prism.Profile} (h : found v route credit qs P n m = true)
    (hc : bias p ∈ Icc (v.c₁:ℝ) v.c₂) (hb : t ∈ Icc (v.t₁:ℝ) v.t₂)
    (hi : v.pole = true ↔ 99/100 ≤ t) {E : Set Frame} (he : Shape E) :
    Offers.paid hp hq ht E := by
  obtain ⟨ok,h⟩ := (Bool.and_eq_true ..).mp h
  let Q := Scenario.inner hp ht hq
  have hr : interpolation p ∈ Icc ((v.c₁/(3/50):ℚ):ℝ) ((v.c₂/(3/50):ℚ):ℝ) := by
    unfold bias at hc
    rw [interpolation]; push_cast
    constructor <;> linarith only [hc.1,hc.2]
  have upper : ∀ i j, Arch.Orbit.averaged (Bank.both (interpolation p) highPairs) i j ≤ actual (Bay.orbit v) i j :=
    Arch.Orbit.bound_ok highPairs hr
  have hn := Bank.both_nn (parameter_bounds hp hq) ((Bool.and_eq_true _ _).mp high_check).1
  rw [Bay.wind_eq] at h
  have hf := Floe.spray_ok (Q := Q) (v.setup hc hb) (First.Inland.Arch.prepared v hp hq ht hi) ok
    hn ((demand_covariant hp hq).meas _) (Arch.Directed.bound_ok highPairs hr)
    (Cap.FastCheck.bound_ok highPairs hr) upper h
  exact by_trim_inner hp hq ht (fun _ _ => add_comm _ _) (fun _ _ => le_rfl) hf he

end SprayCheck

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
