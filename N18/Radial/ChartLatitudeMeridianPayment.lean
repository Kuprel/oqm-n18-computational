import N18.Radial.ChartLatitudeMeridianRollEnd
import N18.Radial.ChartLatitudeMeridianVerified

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid
open Pole

def stored (g : Base) (r : TinyNative.Delta.Rates) (d : Plan) :=
  Balance.cache Native.table g (freeze (bookFor g r d))

def debit (g : Base) (b : Balance.ListBook) (p w : Axis → ℚ) :=
  select (Balance.sumGrid (coupon g p w) b.main).get (Meter.tally b.aside (Meter.series p)).get

theorem debit_ok {Q : Scenario} {K : Bank.Rates} {A : Set Table}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {p w : Axis → ℚ}
    (h : Setup g Q.T) (k : Prepared r Q)
    (hv : d.valid = true) (he : Inside Q.T d.maxLeg)
    (hw : ∀ i, Tiny.partner i → w i = 0)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hp : ∀ i, Tiny.quote K (masses A) i ≤ (p i:ℝ)) :
    ∀ i, masses A i ≤ (debit g (stored g r d) p w i:ℝ) := by
  rw [Plan.valid,Bool.and_eq_true] at hv
  have hz : ∀ i, Tiny.partner i → (w i:ℝ) = 0 := by
    intro i hi
    rw [hw i hi,Rat.cast_zero]
  simp only [debit,stored,Balance.cache,freeze,bookFor,List.map_map]
  exact advance ha ho hu hp (split (roll_mass h k hv.1 p w) (measured h k hv.2 he hz p))

theorem pay_settle {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w m : Axis → ℚ}
    (h : Setup g Q.T) (k : Prepared r Q)
    (hv : d.valid = true) (he : Inside Q.T d.maxLeg)
    (hw : ∀ i, Tiny.partner i → w i = 0)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    (hm : ∀ i, masses A i ≤ (m i:ℝ)) :
    ∀ i, masses A i ≤ ((Balance.settle Pole.tariff U (stored g r d) w m).get i:ℝ) := by
  let p := quotes U m
  let a := (Meter.tally (stored g r d).aside (Meter.series p)).get
  let u := (TinyNative.tabulate (select m (fun i => min (m i) (a i)))).get
  have bound : ∀ i, masses A i ≤ (u i:ℝ) := by
    intro i
    have t := debit_ok h k hv he hw ha ho hu (quotes_ok ha hb hm) i
    by_cases j : 9 ≤ i.1.val
    · simp only [u, Native.get_eq, select, if_pos j, Rat.cast_min]
      exact le_min (hm i) (by simp only [debit, select, if_pos j] at t; exact t)
    · simpa only [u, Native.get_eq, select, if_neg j] using hm i
  intro i
  have t := debit_ok h k hv he hw ha ho hu (quotes_ok ha hb bound) i
  unfold Balance.settle
  rw [Native.get_eq]
  unfold Vault.select
  by_cases j : 9 ≤ i.1.val
  · rw [if_pos j]
    exact bound i
  · rw [if_neg j, Rat.cast_min]
    exact le_min (hm i) (by simp only [debit, select, if_neg j] at t; exact t)

end Grid

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
