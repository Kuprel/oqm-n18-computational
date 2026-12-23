import N18.Radial.ChartFirstInlandSegment

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Endpoint
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta

open Tiny.Cap.FastCheck

def edge (u : ℚ) := board highPairs (u / (3/50)) (u / (3/50))

def quick (v : Tiny.Arch.Range) (P : Route) (n m : ℕ) (z : Values) :=
  usable P && test (Inland.Arch.desk v P) (edge v.c₁) (edge v.c₂) n m z

set_option maxHeartbeats 1600000

theorem paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1)
    {v : Tiny.Arch.Range} {P : Route} {n m : ℕ} {z : Values}
    (h : quick v P n m z = true) (c₀ : 0 ≤ v.c₁) (c₁ : v.c₂ ≤ 3/50)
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
  rw [Inland.Arch.desk_eq] at h
  have single (c : ℚ) (e : c = v.c₁ ∨ c = v.c₂)
      (hc' : ((c/(3/50):ℚ):ℝ) ∈ Icc (0:ℝ) 1) :
      meets ((c/(3/50):ℚ):ℝ) highPairs (required hp hq (tilt t ht)) E := by
    have upper : ∀ i j, Bank.both ((c/(3/50):ℚ):ℝ) highPairs i j ≤ actual (edge c) i j :=
      bound_ok highPairs ⟨le_rfl,le_rfl⟩
    have hn := Bank.both_nn hc' ((Bool.and_eq_true _ _).mp high_check).1
    have leK : ∀ i j, actual (edge c) i j ≤ actual (Inland.Arch.kernel v) i j :=
      endpoint_le highPairs (e.imp (fun h => by rw [h]) (fun h => by rw [h]))
    obtain ⟨hs,hf⟩ := verify (Q := Q) (v.setup hc hb) (Inland.Arch.prepared v hp hq ht hi) ok
      (fun i j => (hn i j).trans (upper i j)) ((demand_covariant hp hq).meas _)
      (e.imp (congrArg edge) (congrArg edge)) leK h
    exact by_trim known_high hc' ((Bool.and_eq_true _ _).mp high_check).1 hs upper
      ((demand_covariant hp hq).meas _) (demand_integrable hp hq _) hf he
  exact paid_of_meets he.1 (between hr (single _ (Or.inl rfl) hi₀) (single _ (Or.inr rfl) hi₁))

end Chart.First.Inland.Endpoint
end
end N18.Interpolation.LabelLaw.Ball
