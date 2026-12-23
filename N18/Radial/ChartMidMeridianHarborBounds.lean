import N18.Radial.ChartMidMeridianHarborField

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

structure Window where
  left : ℚ
  right : ℚ
  low : ℚ
  high : ℚ

structure Bounds where
  low : ℚ
  high : ℚ

def costs (z : Window) (b : Bool) (i : Axis) : ℚ → Sheet → Bounds
  | _, [] => ⟨2,-2⟩
  | l, s :: ss =>
    let r := s.span.right
    let m := (r-l)*rate s b i
    let u := costs z b i r ss
    let sa := if l ≤ z.left then min (-l*z.low) (m-r*z.low) else 2
    let sb := if z.right ≤ r then max (-l*z.high) (m-r*z.high) else -2
    ⟨min sa (m+u.low),max sb (m+u.high)⟩

theorem box {a b c d t : ℝ} (hl : a ≤ t) (hu : t ≤ b) :
    min (-a*d) ((b-a)*c-b*d) ≤ (t-a)*c-t*d ∧
    (t-a)*c-t*d ≤ max (-a*d) ((b-a)*c-b*d) := by
  rcases le_total c d with h|h
  · exact ⟨min_le_of_right_le (by nlinarith),le_max_of_le_left (by nlinarith)⟩
  exact ⟨min_le_of_left_le (by nlinarith),le_max_of_le_right (by nlinarith)⟩

variable {l r : ℚ} {ss : Sheet} {t : ℝ}

theorem lower (z : Window) (b : Bool) (i : Axis) (h : fits r l ss = true)
    (ht : t ∈ Icc (l:ℝ) r) (e : t ≤ z.left) :
    ((costs z b i l ss).low:ℝ) ≤ field b t i l ss - t*z.low := by
  induction ss generalizing l with
  | nil => simp [fits] at h
  | cons s ss ih =>
    rw [fits,Bool.and_eq_true] at h
    have m : s.span.left ≤ l ∧ l ≤ s.span.right := of_decide_eq_true h.1
    rw [field,costs]
    dsimp only
    rw [Rat.cast_min]
    by_cases g : t ≤ (s.span.right:ℝ)
    · rw [if_pos g]
      apply min_le_of_left_le
      rw [if_pos (Rat.cast_le.mp (ht.1.trans e))]
      push_cast
      exact (box ht.1 g).1
    · rw [if_neg g]
      apply min_le_of_right_le
      rw [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,add_sub_assoc]
      obtain ⟨_,hs⟩ := h
      split at hs
      next he => exact False.elim (g (ht.2.trans (Rat.cast_le.mpr (of_decide_eq_true hs).ge)))
      exact add_le_add le_rfl (ih hs ⟨le_of_not_ge g,ht.2⟩)

theorem upper (z : Window) (b : Bool) (i : Axis) (h : fits r l ss = true)
    (ht : t ∈ Icc (l:ℝ) r) (e : (z.right:ℝ) ≤ t) :
    field b t i l ss - t*z.high ≤ ((costs z b i l ss).high:ℝ) := by
  induction ss generalizing l with
  | nil => simp [fits] at h
  | cons s ss ih =>
    rw [fits,Bool.and_eq_true] at h
    have m : s.span.left ≤ l ∧ l ≤ s.span.right := of_decide_eq_true h.1
    rw [field,costs]
    dsimp only
    rw [Rat.cast_max]
    by_cases g : t ≤ (s.span.right:ℝ)
    · rw [if_pos g]
      apply le_max_of_le_left
      rw [if_pos (Rat.cast_le.mp (e.trans g))]
      push_cast
      exact (box ht.1 g).2
    · rw [if_neg g]
      apply le_max_of_le_right
      rw [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,add_sub_assoc]
      obtain ⟨_,hs⟩ := h
      split at hs
      next he => exact False.elim (g (ht.2.trans (Rat.cast_le.mpr (of_decide_eq_true hs).ge)))
      exact add_le_add le_rfl (ih hs ⟨le_of_not_ge g,ht.2⟩)

end Harbor
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
