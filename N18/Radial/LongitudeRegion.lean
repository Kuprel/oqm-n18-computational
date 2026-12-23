import N18.Radial.ThresholdReduced

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Threshold
open N18.Interpolation.LabelLaw.Ball.Offers

def flip (R : Frame) := mirror*R

theorem flip_law : MeasurePreserving flip uniform uniform :=
  measurePreserving_mul_left uniform mirror

theorem field_flip (w : Even) (R : Frame) : field (full w) (flip R) = field (full w) R := by
  have he : keep (full w) = w := by
    funext i j
    fin_cases j <;> simp [full,keep]
  have h := compress (full w) R
  rw [he] at h
  unfold flip
  linarith only [h]

theorem region_flip {D : Direction → Table → ℝ} (h : Covariant D)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (w : Even) :
    flip ⁻¹' region (D (tilt t ht)) w = region (D (tilt t ht)) w := by
  have ha : Align (tilt t ht) (tilt t ht) mirror := mirror_align rfl
  have he (R : Frame) : D (tilt t ht) (northTag (flip R)) =
      D (tilt t ht) (northTag R) := h.transport ha (northTag R)
  ext R
  simp only [region,mem_preimage,mem_ofPred_eq,field_flip,he]

theorem flip_avg {f : Frame → ℝ} (hf : Measurable f) (hi : Integrable f uniform)
    {E : Set Frame} (hm : MeasurableSet E) (he : flip ⁻¹' E = E) :
    (∫ R in E, (f R + f (flip R)) / 2 ∂uniform) = ∫ R in E, f R ∂uniform := by
  have hr := preimage_int flip_law hf (g := f ∘ flip) (fun _ => rfl) hm
  rw [he] at hr
  have hj : Integrable (fun R => f (flip R)) uniform := flip_law.integrable_comp_of_integrable hi
  rw [integral_div,integral_add hi.integrableOn hj.integrableOn]
  simp only [Function.comp_def] at hr
  rw [hr]
  ring

end Threshold
end
end N18.Interpolation.LabelLaw.Ball
