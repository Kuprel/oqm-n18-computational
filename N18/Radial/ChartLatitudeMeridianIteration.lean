import N18.Radial.ChartLatitudeMeridianPlan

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

open Pole

def prices (U : TinyNative.Cells) (m : Axis → ℚ) : Axis → ℚ :=
  (TinyNative.tabulate fun i => TinyNative.sum fun j => U i j * m j).get

theorem prices_ok {K : Bank.Rates} {U : TinyNative.Cells} {m : Axis → ℚ} {A : Set Table}
    (hn : ∀ i j, 0 ≤ K i j) (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    (hm : ∀ i, masses A i ≤ (m i:ℝ)) (i : Axis) :
    Tiny.quote K (masses A) i ≤ (prices U m i:ℝ) := by
  rw [prices, Native.get_eq, Native.sum_eq, Rat.cast_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Rat.cast_mul]
  exact mul_le_mul (hb i j) (hm j) (masses_nn A j) ((hn i j).trans (hb i j))

/-- First bound the secondary masses, then use the improvement to tighten
    the primary masses.  Both steps retain all previous bounds. -/
def refineMass (U : TinyNative.Cells) (g : Base) (r : TinyNative.Delta.Rates) (d : Plan)
    (w : Axis → ℚ) (s : ℚ) (m : Axis → ℚ) :=
  let p := prices U m
  let a := margin g r d p
  let u := (TinyNative.tabulate (select m (fun i => min (m i) (a i)))).get
  let z := priceList g r d.ss (prices U u) w s
  TinyNative.tabulate (select (fun i => min (m i) (z i)) u)

theorem refineMass_ok {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w m : Axis → ℚ}
    (h : Setup g Q.T) (k : Prepared r Q)
    (hv : d.valid = true) (he : Inside Q.T d.maxLeg)
    (hw : ∀ i, Tiny.partner i → w i = 0)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hn : ∀ i j, 0 ≤ K i j) (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    (hm : ∀ i, masses A i ≤ (m i:ℝ)) (s : ℚ) :
    ∀ i, masses A i ≤ ((refineMass U g r d w s m).get i:ℝ) := by
  let p := prices U m
  let a := margin g r d p
  let u := (TinyNative.tabulate (select m (fun i => min (m i) (a i)))).get
  have bound : ∀ i, masses A i ≤ (u i:ℝ) := by
    intro i
    have t := step_ok h k hv he hw ha ho hu (prices_ok hn hb hm) s i
    by_cases j : 9 ≤ i.1.val
    · simp only [u, Native.get_eq, select, if_pos j, Rat.cast_min]
      exact le_min (hm i) (by simpa only [step, select, if_pos j] using t)
    · simpa only [u, Native.get_eq, select, if_neg j] using hm i
  intro i
  have t := step_ok h k hv he hw ha ho hu (prices_ok hn hb bound) s i
  unfold refineMass
  rw [Native.get_eq]
  by_cases j : 9 ≤ i.1.val
  · rw [select, if_pos j]
    exact bound i
  · rw [select, if_neg j, Rat.cast_min]
    exact le_min (hm i) (by simpa only [step, select, if_neg j] using t)

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
