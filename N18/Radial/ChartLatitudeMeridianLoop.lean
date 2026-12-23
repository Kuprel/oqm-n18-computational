import N18.Radial.ChartLatitudeMeridianSettle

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

def budgetLoop (U : TinyNative.Cells) (g : Base) (r : TinyNative.Delta.Rates)
    (d : Plan) (w : Axis → ℚ) (s : ℚ) : ℕ → TinyNative.Index ℚ
  | 0 => TinyNative.tabulate initialMass
  | n+1 =>
    let m := budgetLoop U g r d w s n
    let next := settle U g r d w s m.get
    TinyNative.tabulate fun i => upMass (next.get i)

theorem budgetLoop_ok {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}
    (h : Setup g Q.T) (k : Prepared r Q)
    (hv : d.valid = true) (he : Inside Q.T d.maxLeg)
    (hw : ∀ i, Tiny.partner i → w i = 0)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    (s : ℚ) (n : ℕ) :
    ∀ i, masses A i ≤ ((budgetLoop U g r d w s n).get i:ℝ) := by
  induction n with
  | zero =>
    intro i
    rw [budgetLoop, Native.get_eq]
    exact initialMass_ok ha i
  | succ n ih =>
    intro i
    rw [budgetLoop, Native.get_eq]
    exact (settle_ok h k hv he hw ha ho hu hb ih s i).trans (Rat.cast_le.mpr (upMass_ge _))

def passes (U : TinyNative.Cells) (g : Base) (r : TinyNative.Delta.Rates)
    (d : Plan) (w : Axis → ℚ) (s : ℚ) (n : ℕ) :=
  let m := budgetLoop U g r d w s n
  cleared g r d.ss (finalPrices U m.get) w s

theorem passes_ok {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}
    (h : Setup g Q.T) (k : Prepared r Q)
    (hv : d.valid = true) (he : Inside Q.T d.maxLeg)
    (hw : ∀ i, Tiny.partner i → w i = 0)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    (hn : ∀ i j, 0 ≤ K i j)
    (hk : ∀ i j, K i j = K j i)
    (hz : ∀ i j, live i = false → live j = false → K i j = 0)
    {s : ℚ} {n : ℕ} (hc : passes U g r d w s n = true) : False := by
  have hm := budgetLoop_ok h k hv he hw ha ho hu hb s n
  exact stop h k (Bool.and_eq_true _ _ |>.mp hv).1 hw ha hu hn hb hk hz hm hc

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
