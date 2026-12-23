import N18.Radial.ChartLatitudeFluxComputed

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

open Pole
namespace Linear

def totals (v : Meter.Grid) (m : ℚ) (U : Meter.Kernel) : TinyNative.Index ℚ :=
  TinyNative.tabulate fun i =>
    if 9 ≤ i.1.val then 0 else Credit.cost v (U.get i).get / m

def verify (U V : Meter.Kernel) (w : Meter.Slip) :=
  let q := w.span
  let v := Credit.compute (TinyNative.stash Native.table).val q.slice
  q.passed && Meter.below (totals v q.floor U) w.low &&
    Meter.below (totals v q.floor V) w.high

def accepted (ws : List Meter.Slip) :=
  let U := edge 0
  let V := edge 1
  ws.all (verify U V)

theorem fare {q : Meter.Span} {U : Meter.Kernel} {K : Bank.Rates}
    (hk : ∀ i j, K i j ≤ (U.read i j:ℝ)) (h : Valid q) :
    Fare K q.left q.right (fun i =>
      (Credit.cost (Credit.compute Native.table q.slice) (U.read i) / q.floor : ℚ)) := by
  obtain ⟨hm,hd,hs,hl,hr⟩ := h
  have hm' : (0:ℝ) < q.floor := by exact_mod_cast hm
  have hd' : (q.dust:ℝ) ≤ 1/10 := by
    have e : (q.dust:ℝ) ≤ ((1/10:ℚ):ℝ) := Rat.cast_le.mpr hs
    push_cast at e
    exact e
  refine (speed_of_value hm' hd'
    (interval_contains q.left q.right q.dust q.n hm') hk).fare hm' ?_ hd' (fare_square ?_ ?_) ?_
  · exact_mod_cast hd
  · exact_mod_cast hl
  · exact_mod_cast hr
  intro i
  rw [Rat.cast_div]
  exact div_le_div_of_nonneg_right (Rat.cast_le.mpr (computed q.slice (U.read i))) hm'.le

theorem limited {q : Meter.Span} {U : Meter.Kernel} {a : Array ℕ} {K : Bank.Rates}
    (hk : ∀ i j, K i j ≤ (U.read i j:ℝ)) (h : Valid q)
    (ha : Meter.below (totals (Credit.compute Native.table q.slice) q.floor U) a = true) :
    Limited K q.left q.right (fun i => (Meter.lookup a i:ℝ)) := by
  refine ⟨_,fare hk h,?_⟩
  intro i hi
  have e := of_decide_eq_true (List.all_eq_true.mp ha i (Current.axes_mem i))
  rw [totals,Native.get_eq,if_neg (show ¬ 9 ≤ i.1.val from hi)] at e
  exact Rat.cast_le.mpr e

theorem valid {ws : List Meter.Slip} (h : accepted ws = true) :
    ∀ w ∈ ws, Paid w := by
  intro w hw
  have e := List.all_eq_true.mp h w hw
  simp only [verify,Native.stash_eq,Meter.Span.passed,Bool.and_eq_true,decide_eq_true_eq] at e
  have a := limited (end_bound 0) (q:=w.span) e.1.1 e.1.2
  have b := limited (end_bound 1) (q:=w.span) e.1.1 e.2
  simpa only [Paid,Rat.cast_zero,Rat.cast_one] using And.intro a b

end Linear

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
