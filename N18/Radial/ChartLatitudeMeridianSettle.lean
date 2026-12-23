import N18.Radial.ChartLatitudeMeridianBudget
import N18.Radial.ChartLatitudeMeridianStop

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

/-- First bound the secondary masses, then use the improvement to tighten
    the primary masses.  Both steps retain all previous bounds. -/
def settle (U : TinyNative.Cells) (g : Base) (r : TinyNative.Delta.Rates) (d : Plan)
    (w : Axis → ℚ) (s : ℚ) (m : Axis → ℚ) :=
  let p := quotes U m
  let a := margin g r d p
  let u := (TinyNative.tabulate (select m (fun i => min (m i) (a i)))).get
  let z := priceList g r d.ss (quotes U u) w s
  TinyNative.tabulate (select (fun i => min (m i) (z i)) u)

theorem settle_ok {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w m : Axis → ℚ}
    (h : Setup g Q.T) (k : Prepared r Q)
    (hv : d.valid = true) (he : Inside Q.T d.maxLeg)
    (hw : ∀ i, Tiny.partner i → w i = 0)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    (hm : ∀ i, masses A i ≤ (m i:ℝ)) (s : ℚ) :
    ∀ i, masses A i ≤ ((settle U g r d w s m).get i:ℝ) := by
  let p := quotes U m
  let a := margin g r d p
  let u := (TinyNative.tabulate (select m (fun i => min (m i) (a i)))).get
  have bound : ∀ i, masses A i ≤ (u i:ℝ) := by
    intro i
    have t := step_ok h k hv he hw ha ho hu (quotes_ok ha hb hm) s i
    by_cases j : 9 ≤ i.1.val
    · simp only [u, Native.get_eq, select, if_pos j, Rat.cast_min]
      exact le_min (hm i) (by simpa only [step, select, if_pos j] using t)
    · simpa only [u, Native.get_eq, select, if_neg j] using hm i
  intro i
  have t := step_ok h k hv he hw ha ho hu (quotes_ok ha hb bound) s i
  unfold settle
  rw [Native.get_eq]
  by_cases j : 9 ≤ i.1.val
  · rw [select, if_pos j]
    exact bound i
  · rw [select, if_neg j, Rat.cast_min]
    exact le_min (hm i) (by simpa only [step, select, if_neg j] using t)

def upMass (x : ℚ) : ℚ := ((-(-x * 1000000000000000).floor:ℤ):ℚ)/1000000000000000

theorem upMass_ge (x : ℚ) : x ≤ upMass x := by
  rw [upMass, le_div_iff₀ (by norm_num), Int.cast_neg, neg_mul]
  exact le_neg.mpr (Int.floor_le _)

def initialMass (i : Axis) : ℚ := 2 * TinyNative.Delta.entry (seed Wing.capacity) i

theorem initialMass_ok {K : Bank.Rates} {A : Set Table} {f : Table → ℝ}
    (ha : Obstruction K f A) (i : Axis) : masses A i ≤ (initialMass i:ℝ) := by
  have t := Arch.seed_ok ha i
  rw [Cap.twin,Arch.vector] at t
  rw [initialMass,Rat.cast_mul,Rat.cast_ofNat]
  linarith [masses_nn A (Cap.swap i)]

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
