import N18.Radial.ChartMidMeridianHarbor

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

abbrev Sheet := List Meter.Slip

def rate (s : Meter.Slip) (b : Bool) (i : Axis) :=
  Meter.lookup (if b then s.high else s.low) i

def enters (s : Meter.Slip) (l : ℚ) :=
  decide (s.span.left ≤ l ∧ l ≤ s.span.right)

def fits (r : ℚ) : ℚ → Sheet → Bool
  | _, [] => false
  | l, s :: ss => enters s l &&
    (if ss.isEmpty then decide (s.span.right = r) else fits r s.span.right ss)

noncomputable def field (b : Bool) (t : ℝ) (i : Axis) : ℚ → Sheet → ℝ
  | _, [] => 0
  | l, s :: ss =>
    if t ≤ (s.span.right:ℝ) then (t-l) * rate s b i
    else ((s.span.right:ℝ)-l) * rate s b i + field b t i s.span.right ss

theorem start {b : Bool} {l r : ℚ} {ss : Sheet}
    (h : fits r l ss = true) (i : Axis) : field b (l:ℝ) i l ss = 0 := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    rw [fits,Bool.and_eq_true] at h
    have e := Rat.cast_le (K:=ℝ) |>.mpr (of_decide_eq_true h.1).2
    rw [field,if_pos e,sub_self,zero_mul]

theorem paid_rate {s : Meter.Slip} (h : Paid s) (b : Bool) :
    Fare (corner b) s.span.left s.span.right (fun i => (rate s b i : ℝ)) := by
  have hf : Limited (corner b) s.span.left s.span.right (fun i => (rate s b i : ℝ)) := by
    cases b
    · exact h.1
    · exact h.2
  refine hf.full (separated b) fun i => ?_
  unfold rate Meter.lookup
  push_cast
  positivity

theorem head_piece {l : ℚ} {s : Meter.Slip} (b : Bool) (ss : Sheet)
    (hl : enters s l = true) (h : Paid s) :
    Path (corner b) l s.span.right (fun t i => field b t i l (s::ss)) := by
  have g := (paid_rate h b).narrow (Rat.cast_le.mpr (of_decide_eq_true hl).1) le_rfl
  refine (line g).shift (fun i => -(l:ℝ)*rate s b i) ?_
  intro t ht i
  rw [field,if_pos ht.2]
  ring

theorem covered {l r : ℚ} {ss : Sheet}
    (hv : ∀ s ∈ ss, Paid s) (h : fits r l ss = true) (b : Bool) :
    Path (corner b) l r (fun t i => field b t i l ss) := by
  induction ss generalizing l with
  | nil => simp [fits] at h
  | cons s ss ih =>
    rw [fits,Bool.and_eq_true] at h
    have a := head_piece b ss h.1 (hv s (List.mem_cons_self ..))
    obtain ⟨_,h⟩ := h
    split at h
    · rw [← of_decide_eq_true h]
      exact a
    refine a.join ((ih (fun z hz => hv z (List.mem_cons_of_mem _ hz)) h).shift
      (fun i => ((s.span.right:ℝ)-l)*rate s b i) ?_)
    intro t ht i
    rw [field]
    split
    next e =>
      rw [le_antisymm e ht.1, start h, zero_add]
    exact add_comm _ _

end Harbor
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
