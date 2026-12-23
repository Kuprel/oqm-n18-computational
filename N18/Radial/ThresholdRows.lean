import N18.Radial.ThresholdField

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Threshold
open N18.Interpolation.LabelLaw.Ball.Offers

structure HasWaves (f : Pair → ℝ) : Prop extends Positive f where
  rows : ∀ (s b : Bool) (E : Set Frame),
    InField (fun R => ∫ S in E, f (northTag R,tag s b S) ∂uniform)
  cols : ∀ E : Set Frame, InField (fun R => ∫ S in E, f (northTag S,northTag R) ∂uniform)

namespace HasWaves

variable {f g : Pair → ℝ}

theorem zero : HasWaves (fun _ => 0) := by
  refine ⟨Positive.zero,fun _ _ _ => ?_,fun _ => ?_⟩ <;> simp only [integral_zero] <;>
    exact InField.zero

theorem add (hf : HasWaves f) (hg : HasWaves g) : HasWaves (fun x => f x + g x) := by
  refine ⟨hf.toPositive.add hg.toPositive,fun s b E => ?_,fun E => ?_⟩
  · have hi (a : Pair → ℝ) (ha : Positive a) (R : Frame) :
        Integrable (fun S => a (northTag R,tag s b S)) uniform :=
      ha.line (measurable_const.prodMk (tag_meas s b))
    simp_rw [show ∀ R, (∫ S in E, f (northTag R,tag s b S) + g (northTag R,tag s b S) ∂uniform) =
      (∫ S in E, f (northTag R,tag s b S) ∂uniform) +
      (∫ S in E, g (northTag R,tag s b S) ∂uniform) from fun R =>
        integral_add (hi _ hf.toPositive R).integrableOn (hi _ hg.toPositive R).integrableOn]
    exact (hf.rows s b E).add (hg.rows s b E)
  · have hi (a : Pair → ℝ) (ha : Positive a) (R : Frame) :
        Integrable (fun S => a (northTag S,northTag R)) uniform :=
      ha.line ((tag_meas true true).prodMk measurable_const)
    simp_rw [show ∀ R, (∫ S in E, f (northTag S,northTag R) + g (northTag S,northTag R) ∂uniform) =
      (∫ S in E, f (northTag S,northTag R) ∂uniform) +
      (∫ S in E, g (northTag S,northTag R) ∂uniform) from fun R =>
        integral_add (hi _ hf.toPositive R).integrableOn (hi _ hg.toPositive R).integrableOn]
    exact (hf.cols E).add (hg.cols E)

theorem scale (hf : HasWaves f) {c : ℝ} (hc : 0 ≤ c) : HasWaves (fun x => c*f x) := by
  refine ⟨hf.toPositive.scale hc,fun s b E => ?_,fun E => ?_⟩
  · simp_rw [integral_const_mul]
    exact (hf.rows s b E).scale c
  · simp_rw [integral_const_mul]
    exact (hf.cols E).scale c

theorem mix (hf : HasWaves f) (hg : HasWaves g) {t : ℝ} (h : 0 ≤ t) (ht : t ≤ 1) :
    HasWaves (fun x => blend t (f x) (g x)) :=
  (hf.scale (sub_nonneg.mpr ht)).add (hg.scale h)

theorem patch (k : Bool) {q : Patch} (hq : q.check = true) (hg : fits q = true) :
    HasWaves (q.offer k) := by
  refine ⟨Positive.patch k hq,fun s b E => ?_,fun E => ?_⟩
  · change InField (fun R => ∫ S in E, q.offer k (send s b (R,S)) ∂uniform)
    simp_rw [Patch.offer_at]
    by_cases h : (s,b) = (q.straight,q.positive)
    · simp only [if_pos h]
      exact InField.row k E hq (of_decide_eq_true hg).1
    · simp only [if_neg h,integral_zero]
      exact InField.zero
  · change InField (fun R => ∫ S in E, q.offer k (send true true (S,R)) ∂uniform)
    simp_rw [Patch.offer_at]
    by_cases h : (true,true) = (q.straight,q.positive)
    · simp only [if_pos h,q.line_eq k hq E]
      exact InField.column k (Node.coord E) ((of_decide_eq_true hg).2 h)
    · simp only [if_neg h,integral_zero]
      exact InField.zero

theorem patches (k : Bool) {ps : List Patch} (h : check ps = true) (hg : ps.all fits = true) :
    HasWaves (density k ps) := by
  have hh := ((Bool.and_eq_true _ _).mp h).1
  clear h
  induction ps with
  | nil => exact zero
  | cons q ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hh hg
    exact (patch k hh.1 hg.1).add (ih hg.2 hh.2)

end HasWaves
end Threshold

end
end N18.Interpolation.LabelLaw.Ball
