import N18.Radial.ChartTinyArchSaltRows
import N18.Radial.ChartFirstInlandWind
import N18.Radial.ChartLatitudeDawn

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Bay
open Cap.FastCheck Threshold

set_option maxRecDepth 6000
set_option maxHeartbeats 550000

def signed (v : Range) :=
  Arch.Directed.rawAt highPairs (v.c₁/(3/50)) (v.c₂/(3/50))

def orbit (v : Range) :=
  Arch.Orbit.kernelAt highPairs (v.c₁/(3/50)) (v.c₂/(3/50))

def wind (v : Range) (P : Route) : TinyNative.Delta.Directed.Wind :=
  TinyNative.Thin.wind Native.table (lowPairs.map (Pole.Native.entry true))
    (highPairs.map (Pole.Native.entry false)) (v.c₁/(3/50)) (v.c₂/(3/50))
    Pole.tariff Wing.capacity v.baseFrame (First.Inland.Arch.books v) (corridors P)

theorem wind_eq (v : Range) (P : Route) :
    wind v P = ⟨signed v,First.Inland.Arch.kernel v,
      boardDesk (orbit v) v.baseFrame (First.Inland.Arch.books v) P⟩ := by
  simp only [wind,TinyNative.Thin.wind_eq,TinyNative.Delta.Directed.wind,signed,Arch.Directed.rawAt,
    TinyNative.Delta.Directed.raw,First.Inland.Arch.kernel,board,TinyNative.Cap.board,orbit,
    Arch.Orbit.kernelAt,TinyNative.Delta.Orbit.board,Native.stash_eq,boardDesk]

def found (v : Range) (ν : ℕ) (credit : Values) (beta : Values) (ss : List Rank.Segment)
    (P : Route) (n m : ℕ) (z : Values) :=
  usable P && Floe.saltCheck ν (wind v P) credit n m z beta ss

theorem paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1)
    {ν : ℕ} {v : Range} {P : Route} {n m : ℕ} {z credit : Values} {beta : Values}
    {ss : List Rank.Segment} (h : found v ν credit beta ss P n m z = true)
    (hc : bias p ∈ Icc (v.c₁:ℝ) v.c₂) (hb : t ∈ Icc (v.t₁:ℝ) v.t₂)
    (hi : v.pole = true ↔ 99/100 ≤ t) {E : Set Frame} (he : Shape E) :
    Offers.paid hp hq ht E := by
  obtain ⟨ok,h⟩ := (Bool.and_eq_true ..).mp h
  let Q := Scenario.inner hp ht hq
  have hr : interpolation p ∈ Icc ((v.c₁/(3/50):ℚ):ℝ) ((v.c₂/(3/50):ℚ):ℝ) := by
    unfold bias at hc
    rw [interpolation]; push_cast
    constructor <;> linarith only [hc.1,hc.2]
  have upper : ∀ i j, Arch.Orbit.averaged (Bank.both (interpolation p) highPairs) i j ≤ actual (orbit v) i j :=
    Arch.Orbit.bound_ok highPairs hr
  have hn := Bank.both_nn (parameter_bounds hp hq) ((Bool.and_eq_true _ _).mp high_check).1
  rw [wind_eq] at h
  have hf := Floe.salt_ok (Q := Q) (v.setup hc hb) (First.Inland.Arch.prepared v hp hq ht hi) ok
    hn ((demand_covariant hp hq).meas _) (Arch.Directed.bound_ok highPairs hr)
    (Cap.FastCheck.bound_ok highPairs hr) upper h
  exact by_trim_inner hp hq ht (fun _ _ => add_comm _ _) (fun _ _ => le_rfl) hf he

end Bay

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
