import N18.Radial.HeightLaw
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


def reply (k : Bool) (x : ℝ) := if k then bit x else bit (roots x)

theorem reply_meas (k : Bool) : Measurable (reply k) := by
  cases k
  · exact bit_meas.comp (show Continuous roots by unfold roots; fun_prop).measurable
  · exact bit_meas

def alternating (k : Bool) (n : ℕ) (x : ℝ) := x^n * sign (reply k x)

theorem alternating_meas (k : Bool) (n : ℕ) : Measurable (alternating k n) :=
  (measurable_id.pow_const n).mul ((measurable_of_countable sign).comp (reply_meas k))

theorem alternating_int (k : Bool) (n : ℕ) :
    Integrable (fun R => alternating k n (zed R)) uniform :=
  sign_integrable (continuous_integrable (zed_cont.pow n)) ((reply_meas k).comp zed_cont.measurable)

theorem avg_abs (f : ℝ → ℝ) (hf : Measurable f)
    (hi : Integrable (fun R => f (zed R)) uniform)
    (hj : Integrable (fun R => f (-zed R)) uniform) :
    (∫ R, f (zed R) ∂uniform) = ∫ x in Icc (0:ℝ) 1, (f x+f (-x))/2 := by
  have h (x : ℝ) : (f |x|+f (-|x|))/2 = (f x+f (-x))/2 := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,neg_neg,add_comm]
  have hm : Measurable (fun x : ℝ => (f x+f (-x))/2) :=
    (hf.add (hf.comp measurable_id.neg)).div_const _
  rw [← absolute_law,integral_map zed_cont.abs.measurable.aemeasurable hm.aestronglyMeasurable]
  simp_rw [h]
  rw [integral_div,integral_add hi hj,zed_rev]
  ring

def band := Icc (1/2:ℝ) (37/40)

theorem root_sign {x : ℝ} (hx : 0 < x) (ha : x ≠ 1/2) (hb : x ≠ 37/40) :
    (x ∈ band → roots x < 0) ∧ (x ∉ band → 0 < roots x) := by
  unfold roots
  rcases lt_or_gt_of_ne ha with h|h
  · have hl : x^2-(1/2:ℝ)^2 < 0 := by nlinarith
    have hr : x^2-(37/40:ℝ)^2 < 0 := by nlinarith
    exact ⟨fun e => False.elim (h.not_ge e.1),fun _ =>
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hx hl) hr⟩
  have hl : 0 < x^2-(1/2:ℝ)^2 := by nlinarith
  rcases lt_or_gt_of_ne hb with j|j
  · have hr : x^2-(37/40:ℝ)^2 < 0 := by nlinarith
    exact ⟨fun _ => mul_neg_of_pos_of_neg (mul_pos hx hl) hr,
      fun e => False.elim (e ⟨h.le,j.le⟩)⟩
  have hr : 0 < x^2-(37/40:ℝ)^2 := by nlinarith
  exact ⟨fun e => False.elim (j.not_ge e.2),fun _ => mul_pos (mul_pos hx hl) hr⟩

def penalty (k : Bool) : ℚ := if k then 0 else 2
def odd_part (n : ℕ) : ℚ := (1-(-1:ℚ)^n)/2

theorem alternating_pair (k : Bool) (n : ℕ) {x : ℝ}
    (hx : 0 < x) (ha : x ≠ 1/2) (hb : x ≠ 37/40) :
    (alternating k n x+alternating k n (-x))/2 =
      (odd_part n:ℝ)*(x^n - (penalty k:ℝ)*band.indicator (fun y => y^n) x) := by
  have hn : roots (-x) = -roots x := by unfold roots; ring
  have e : (-x)^n = (-1:ℝ)^n*x^n := by rw [← mul_pow,neg_one_mul]
  unfold odd_part alternating
  push_cast
  rw [e]
  cases k
  · by_cases h : x ∈ band
    · have hl := (root_sign hx ha hb).1 h
      simp [penalty,reply,bit,hn,hl.not_ge,hl.le,sign,indicator_of_mem h]
      ring
    · have hl := (root_sign hx ha hb).2 h
      simp [penalty,reply,bit,hn,hl.le,hl.not_ge,sign,indicator_of_notMem h]
      ring
  · simp [penalty,reply,bit,sign,hx.le,hx.not_ge]
    ring

end
end N18.Interpolation.LabelLaw.Ball
