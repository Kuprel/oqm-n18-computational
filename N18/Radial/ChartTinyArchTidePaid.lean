import N18.Radial.ChartTinyArchTideConclude
import N18.Radial.ChartFirstInlandSegment

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Tide
open Quick Fleet
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

def endpoint (c : ℚ) :=
  Arch.Directed.rawAt highPairs (c/(3/50)) (c/(3/50))

open Ribbon (Fan)
open Cap.FastCheck Threshold
set_option maxRecDepth 6000
set_option maxHeartbeats 550000

def found (fan : Fan) (v : Range) (route : SprayCheck.Plan) (credit : Values) (qs : List Prism.Profile)
    (P : Route) (n m : ℕ) :=
  usable P && check fan route v (Bay.wind v P) (endpoint v.c₁) (endpoint v.c₂) credit n m qs

theorem paid {fan : Fan} {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1)
    {route : SprayCheck.Plan} {v : Range} {P : Route} {n m : ℕ} {credit : Values}
    {qs : List Prism.Profile} (h : found fan v route credit qs P n m = true)
    (c₀ : 0 ≤ v.c₁) (c₁ : v.c₂ ≤ 3/50)
    (hc : bias p ∈ Icc (v.c₁:ℝ) v.c₂) (hb : t ∈ Icc (v.t₁:ℝ) v.t₂)
    (hi : v.pole = true ↔ 99/100 ≤ t) {E : Set Frame} (he : Shape E) :
    Offers.paid hp hq ht E := by
  obtain ⟨ok,h⟩ := (Bool.and_eq_true ..).mp h
  let Q := Scenario.inner hp ht hq
  have hr : interpolation p ∈ Icc ((v.c₁/(3/50):ℚ):ℝ) ((v.c₂/(3/50):ℚ):ℝ) := by
    unfold bias at hc
    rw [interpolation]; push_cast
    constructor <;> linarith only [hc.1,hc.2]
  have hi₀ : ((v.c₁/(3/50):ℚ):ℝ) ∈ Icc (0:ℝ) 1 := by
    refine ⟨Rat.cast_nonneg.mpr (div_nonneg c₀ (by norm_num)),?_⟩
    exact hr.1.trans (parameter_bounds hp hq).2
  have hi₁ : ((v.c₂/(3/50):ℚ):ℝ) ∈ Icc (0:ℝ) 1 := by
    refine ⟨(parameter_bounds hp hq).1.trans hr.2,?_⟩
    exact_mod_cast (div_le_one (show (0:ℚ) < 3/50 by norm_num)).mpr c₁
  rw [Bay.wind_eq] at h
  have single (c : ℚ) (e : c = v.c₁ ∨ c = v.c₂)
      (hc' : ((c/(3/50):ℚ):ℝ) ∈ Icc (0:ℝ) 1) :
      meets ((c/(3/50):ℚ):ℝ) highPairs (required hp hq (tilt t ht)) E := by
    have bound : ((c/(3/50):ℚ):ℝ) ∈ Icc ((v.c₁/(3/50):ℚ):ℝ) ((v.c₂/(3/50):ℚ):ℝ) := by
      rcases e with h|h
      · rw [h]; exact ⟨le_rfl,hr.1.trans hr.2⟩
      · rw [h]; exact ⟨hr.1.trans hr.2,le_rfl⟩
    have upper : ∀ i j, Tiny.Arch.Orbit.averaged (Bank.both ((c/(3/50):ℚ):ℝ) highPairs) i j ≤ actual (Bay.orbit v) i j :=
      Tiny.Arch.Orbit.bound_ok highPairs bound
    have hn := Bank.both_nn hc' ((Bool.and_eq_true _ _).mp high_check).1
    have edge : ∀ i j, Bank.both ((c/(3/50):ℚ):ℝ) highPairs i j ≤ actual (endpoint c) i j :=
      Arch.Directed.bound_ok highPairs ⟨le_rfl,le_rfl⟩
    have raw : ∀ i j, Bank.both ((c/(3/50):ℚ):ℝ) highPairs i j ≤ actual (Bay.signed v) i j := by
      apply Tiny.Arch.Directed.bound_ok highPairs
      rcases e with h|h
      · rw [h]; exact ⟨le_rfl,hr.1.trans hr.2⟩
      · rw [h]; exact ⟨hr.1.trans hr.2,le_rfl⟩
    have full : ∀ i j, Bank.both ((c/(3/50):ℚ):ℝ) highPairs i j ≤ actual (First.Inland.Arch.kernel v) i j := by
      apply Tiny.Cap.FastCheck.bound_ok highPairs
      rcases e with h|h
      · rw [h]; exact ⟨le_rfl,hr.1.trans hr.2⟩
      · rw [h]; exact ⟨hr.1.trans hr.2,le_rfl⟩
    have hf := conclude (fan := fan) (Q := Q) (box := v) (v.setup hc hb)
      (FineCheck.sameFirst v) (FineCheck.sameSecond v) (Floe.pick_half (T := Q.T) (v := v) hc hb) (First.Inland.Arch.prepared v hp hq ht hi) ok
      hn ((demand_covariant hp hq).meas _) raw full upper
      (e.imp (congrArg endpoint) (congrArg endpoint)) edge h
    exact Tiny.by_trim known_high hc' ((Bool.and_eq_true _ _).mp high_check).1
      (fun _ _ => add_comm _ _) (fun _ _ => le_rfl)
      ((demand_covariant hp hq).meas _) (demand_integrable hp hq _) hf he
  exact paid_of_meets he.1 (First.Inland.Endpoint.between hr (single _ (Or.inl rfl) hi₀) (single _ (Or.inr rfl) hi₁))

end Tide

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
