import N18.Radial.ChartLatitudeFluxRun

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

def blendBill (a b r : ℚ) := (1-r)*a + r*b

def totalsAt (P : PatchBox) (n : ℕ) (A : ℕ → FareRow) (i : Axis) :=
  let f := blendBill (costAt P n A false i) (costAt P n A true i)
  max (f (P.small/(3/50))) (f (P.large/(3/50)))

def checks (P : PatchBox) (n : ℕ) (A : ℕ → FareRow) (w : Axis → ℚ) :=
  fullCover P n A && Current.axes.all fun i =>
    decide (totalsAt P n A i ≤ w i ∧ (9 ≤ i.1.val → w i = 0))

theorem checked_rates {P : PatchBox} {T : Tilt} {n : ℕ} {A : ℕ → FareRow}
    {r : ℝ} {w : Axis → ℚ}
    (h : P.contains T) (ht : T.t < 1) (e : checks P n A w = true)
    (hv : ∀ j < n+1, (A j).valid)
    (hr : r ∈ Icc (0:ℝ) 1)
    (hs : r ∈ Icc ((P.small/(3/50):ℚ):ℝ) ((P.large/(3/50):ℚ):ℝ)) :
    FreeBound T (Bank.both r highPairs) (fun i => (w i:ℝ)) ∧
      ∀ i, Tiny.partner i → w i = 0 := by
  rw [checks,Bool.and_eq_true] at e
  have g (i : Axis) := of_decide_eq_true (List.all_eq_true.mp e.2 i (Current.axes_mem i))
  refine ⟨all_rates h ht e.1 hv hr ?_, fun i => (g i).2⟩
  intro i
  apply le_trans _ (Rat.cast_le.mpr (g i).1)
  rw [totalsAt,Rat.cast_max]
  let a : ℝ := costAt P n A false i
  let b : ℝ := costAt P n A true i
  rcases le_total a b with z|z
  · apply le_max_of_le_right
    rw [blendBill,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
    dsimp only [a,b] at z
    linarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr z)]
  apply le_max_of_le_left
  rw [blendBill,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
  dsimp only [a,b] at z
  linarith only [mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr z)]

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
