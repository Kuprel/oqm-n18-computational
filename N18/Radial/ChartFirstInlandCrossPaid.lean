import N18.Radial.ChartFirstInlandCrossVerify

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Crosswind
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Tiny.Cap.FastCheck
open Inland.Arch (window)
open TinyNative.Delta.Quick

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def signed (v : Tiny.Arch.Range) :=
  Tiny.Arch.Directed.rawAt highPairs (v.c₁/(3/50)) (v.c₂/(3/50))

def wind (v : Tiny.Arch.Range) (P : Route) : TinyNative.Delta.Directed.Wind :=
  TinyNative.Thin.wind Native.table (lowPairs.map (Pole.Native.entry true))
    (highPairs.map (Pole.Native.entry false)) (v.c₁/(3/50)) (v.c₂/(3/50))
    Pole.tariff Wing.capacity v.baseFrame (Inland.Arch.books v) (corridors P)

theorem wind_eq (v : Tiny.Arch.Range) (P : Route) :
    wind v P = ⟨signed v,Inland.Arch.kernel v,
      boardDesk (OrbitStep.kernel v) v.baseFrame (Inland.Arch.books v) P⟩ := by
  simp only [wind,TinyNative.Thin.wind_eq,TinyNative.Delta.Directed.wind,signed,Tiny.Arch.Directed.rawAt,
    TinyNative.Delta.Directed.raw,Inland.Arch.kernel,board,TinyNative.Cap.board,OrbitStep.kernel,
    Tiny.Arch.Orbit.kernelAt,TinyNative.Delta.Orbit.board,Native.stash_eq,boardDesk]

variable (credit : Values)

def quick (v : Tiny.Arch.Range) (P : Route) (n m : ℕ) (z : Values) :=
  usable P && check (wind v P) (OrbitPair.edge v.c₁) (OrbitPair.edge v.c₂) credit n m z

set_option maxHeartbeats 600000

theorem paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1)
    {v : Tiny.Arch.Range} {P : Route} {n m : ℕ} {z : Values}
    (h : quick credit v P n m z = true) (c₀ : 0 ≤ v.c₁) (c₁ : v.c₂ ≤ 3/50)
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
  rw [wind_eq] at h
  have single (c : ℚ) (e : c = v.c₁ ∨ c = v.c₂)
      (hc' : ((c/(3/50):ℚ):ℝ) ∈ Icc (0:ℝ) 1) :
      meets ((c/(3/50):ℚ):ℝ) highPairs (required hp hq (tilt t ht)) E := by
    have upper : ∀ i j, Tiny.Arch.Orbit.averaged (Bank.both ((c/(3/50):ℚ):ℝ) highPairs) i j ≤ actual (OrbitPair.edge c) i j :=
      Tiny.Arch.Orbit.bound_ok highPairs ⟨le_rfl,le_rfl⟩
    have hn := Bank.both_nn hc' ((Bool.and_eq_true _ _).mp high_check).1
    have leK : ∀ i j, actual (OrbitPair.edge c) i j ≤ actual (OrbitStep.kernel v) i j := by
      intro i j
      rw [OrbitPair.edge,OrbitStep.kernel,← Tiny.Arch.Orbit.edge,← Tiny.Arch.Orbit.edge,max_self]
      rcases e with h|h
      · rw [h]
        exact le_max_left _ _
      · rw [h]
        exact le_max_right _ _
    have raw : ∀ i j, Bank.both ((c/(3/50):ℚ):ℝ) highPairs i j ≤ actual (signed v) i j := by
      apply Tiny.Arch.Directed.bound_ok highPairs
      rcases e with h|h
      · rw [h]; exact ⟨le_rfl,hr.1.trans hr.2⟩
      · rw [h]; exact ⟨hr.1.trans hr.2,le_rfl⟩
    have full : ∀ i j, Bank.both ((c/(3/50):ℚ):ℝ) highPairs i j ≤ actual (Inland.Arch.kernel v) i j := by
      apply Tiny.Cap.FastCheck.bound_ok highPairs
      rcases e with h|h
      · rw [h]; exact ⟨le_rfl,hr.1.trans hr.2⟩
      · rw [h]; exact ⟨hr.1.trans hr.2,le_rfl⟩
    have hf := verify (Q := Q) (v.setup hc hb) (Inland.Arch.prepared v hp hq ht hi) ok
      hn ((demand_covariant hp hq).meas _) raw full upper
      (e.imp (congrArg OrbitPair.edge) (congrArg OrbitPair.edge)) leK h
    exact Tiny.by_trim known_high hc' ((Bool.and_eq_true _ _).mp high_check).1
      (fun _ _ => add_comm _ _) (fun _ _ => le_rfl)
      ((demand_covariant hp hq).meas _) (demand_integrable hp hq _) hf he
  exact paid_of_meets he.1 (Endpoint.between hr (single _ (Or.inl rfl) hi₀) (single _ (Or.inr rfl) hi₁))


end Chart.First.Inland.Crosswind
end
end N18.Interpolation.LabelLaw.Ball
