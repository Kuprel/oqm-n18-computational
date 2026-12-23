import N18.Radial.ChartMidMeridianHarborTransit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1150000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

namespace Harbor

structure Invoice where
  sheet : Sheet
  segment : Range
  low : Meter.Slip
  high : Meter.Slip

def validFor (P : PatchBox) (a : Invoice) :=
  accepts P a.segment && fits a.segment.r a.segment.l a.sheet

def ask (P : PatchBox) (a : Invoice) (b : Bool) (i : Axis) :=
  amount P a.segment a.sheet b i (rate a.low b i) (rate a.high b i)

def total (P : PatchBox) (a : Invoice) (i : Axis) :=
  let f := blendBill (ask P a false i) (ask P a true i)
  max (f (P.small/(3/50))) (f (P.large/(3/50)))

def verify (P : PatchBox) (a : Invoice) (w : Axis → ℚ) :=
  validFor P a && Current.axes.all fun i =>
    decide (total P a i ≤ w i ∧ (9 ≤ i.1.val → w i = 0))

variable {P : PatchBox} {T : Tilt} {a : Invoice}

theorem chargePaid (h : P.contains T) (ht : T.t < 1)
    (hv : ∀ s ∈ a.sheet, Paid s) (e : validFor P a = true) (b : Bool) :
    FreeBound T (corner b) (fun i => (ask P a b i:ℝ)) := by
  rw [validFor,Bool.and_eq_true] at e
  obtain ⟨_,hd,he⟩ := limits h e.1
  have hle : (T.starRotation false).h ≤ (T.starRotation true).h := by
    rw [← sub_nonneg,span_star]
    exact mul_nonneg T.bias.1 (reach_nn _)
  exact (covered hv e.2 b _ _ hd.1 he.2 hle (star_u_pos T ht false)
    (star_u_pos T ht true) rfl rfl).paid (fun i => transit_fee h e.1 e.2 b i _ _)

theorem cleared {r : ℝ} {w : Axis → ℚ}
    (h : P.contains T) (ht : T.t < 1) (e : verify P a w = true)
    (hv : ∀ s ∈ a.sheet, Paid s)
    (hr : r ∈ Icc (0:ℝ) 1)
    (hs : r ∈ Icc ((P.small/(3/50):ℚ):ℝ) ((P.large/(3/50):ℚ):ℝ)) :
    FreeBound T (Bank.both r highPairs) (fun i => (w i:ℝ)) ∧
      ∀ i, Tiny.partner i → w i = 0 := by
  rw [verify,Bool.and_eq_true] at e
  have g (i : Axis) := of_decide_eq_true (List.all_eq_true.mp e.2 i (Current.axes_mem i))
  have hl : FreeBound T (Bank.both 0 highPairs) (fun i => (ask P a false i:ℝ)) :=
    chargePaid h ht hv e.1 false
  have hu : FreeBound T (Bank.both 1 highPairs) (fun i => (ask P a true i:ℝ)) :=
    chargePaid h ht hv e.1 true
  refine ⟨hl.blend hu hr ?_, fun i => (g i).2⟩
  intro i
  apply le_trans _ (Rat.cast_le.mpr (g i).1)
  rw [total]
  rw [Rat.cast_max]
  let a₀ : ℝ := ask P a false i
  let b₀ : ℝ := ask P a true i
  rcases le_total a₀ b₀ with z|z
  · apply le_max_of_le_right
    rw [blendBill,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
    dsimp only [a₀,b₀] at z
    linarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr z)]
  apply le_max_of_le_left
  rw [blendBill,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
  dsimp only [a₀,b₀] at z
  linarith only [mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr z)]

end Harbor
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
