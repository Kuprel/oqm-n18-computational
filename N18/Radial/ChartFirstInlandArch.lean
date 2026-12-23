import N18.Radial.ChartTinyArchRapid
import N18.Radial.ChartTinyArchCruise

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Arch
open Tiny Tiny.Arch
open Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Pole N18.Radial.TinyNative.Delta

variable (v : Tiny.Arch.Range)

def books : TinyNative.Delta.Rates :=
  ⟨Native.book (if v.pole then Records.polar else Records.low),
    Native.book Records.high,TinyNative.encode (50/3)⟩

def kernel := Cap.FastCheck.board highPairs (v.c₁/(3/50)) (v.c₂/(3/50))

def desk (P : Route) :=
  assemble Native.table (lowPairs.map (Pole.Native.entry true))
    (highPairs.map (Pole.Native.entry false)) (v.c₁/(3/50)) (v.c₂/(3/50))
    Pole.tariff Wing.capacity v.baseFrame (books v) (corridors P)

theorem desk_eq (P : Route) :
    desk v P = boardDesk (kernel v) v.baseFrame (books v) P := by
  simp only [desk,assemble,Native.stash_eq,boardDesk,kernel,Cap.FastCheck.board]

theorem prepared {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100)
    (ht : t ∈ Icc (0:ℝ) 1) (hi : v.pole = true ↔ 99/100 ≤ t) :
    Prepared (books v) (Scenario.inner hp ht hq) := by
  refine ⟨?_,rfl,?_⟩
  · change Native.book (if v.pole then Records.polar else Records.low) =
      Native.book (Source.first t).data
    rw [Source.first]
    by_cases e : v.pole = true
    · rw [if_pos e,if_pos (hi.mp e)]; rfl
    rw [if_neg e,if_neg (mt hi.mpr e)]; rfl
  change (TinyNative.encode (50/3)).interval.Holds (3/50:ℝ)⁻¹
  rw [Native.coefficient_eq,show (3/50:ℝ)⁻¹ = ((50/3:ℚ):ℝ) by norm_num]
  exact Fixed.Series.coefficient_ok _

open Cap.FastCheck

def quick (v : Tiny.Arch.Range) (P : Route) (n m : ℕ) (z : Values) :=
  usable P && Quick.check (desk v P) n m z


theorem quick_paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1)
    {v : Tiny.Arch.Range} {P : Route} {n m : ℕ} {z : Values} (h : quick v P n m z = true)
    (hc : bias p ∈ Icc (v.c₁:ℝ) v.c₂) (hb : t ∈ Icc (v.t₁:ℝ) v.t₂)
    (hi : v.pole = true ↔ 99/100 ≤ t) {E : Set Frame} (he : Shape E) :
    Offers.paid hp hq ht E := by
  obtain ⟨ok,h⟩ := (Bool.and_eq_true ..).mp h
  let Q := Scenario.inner hp ht hq
  have hr : interpolation p ∈ Icc ((v.c₁/(3/50):ℚ):ℝ) ((v.c₂/(3/50):ℚ):ℝ) := by
    unfold bias at hc
    rw [interpolation]; push_cast
    constructor <;> linarith only [hc.1,hc.2]
  have upper : ∀ i j, Bank.both (interpolation p) highPairs i j ≤ actual (kernel v) i j :=
    bound_ok highPairs hr
  have hn := Bank.both_nn (parameter_bounds hp hq) ((Bool.and_eq_true _ _).mp high_check).1
  rw [desk_eq] at h
  obtain ⟨hs,hf⟩ := Fleet.verify (Q := Q) (v.setup hc hb) (prepared v hp hq ht hi) ok
    (fun i j => (hn i j).trans (upper i j)) ((demand_covariant hp hq).meas _) h
  exact by_trim_inner hp hq ht hs upper hf he

end Chart.First.Inland.Arch
end
end N18.Interpolation.LabelLaw.Ball
