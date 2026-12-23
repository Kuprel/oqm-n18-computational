import N18.Radial.ChartMidOverlap
import N18.Radial.ChartMidRadius

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real

def whole (j : Fin 22) (h : Fin 4) : ℚ :=
  if h = 0 then (catalogue j).node.mass else 0

def total : V 88 := fun i => whole (index88.symm i).1 (index88.symm i).2

theorem signal_mean (j : Fin 22) (a : Fin 4) :
    (∫ R, signal j a R ∂uniform) = (whole j a:ℝ) := by
  by_cases h : a = 0
  · have t : ∀ x, tone 0 x = 1 := fun x => by simp [tone,frequency]
    simp only [signal,h,t,mul_one,whole,if_true]
    exact (catalogue j).node.mean (node_valid j)
  have q := Mesh.independent (height_cont j) (tone_cont a) (fun x _ => height_abs j x)
    (fun _ _ => abs_cos_le_one _)
  rw [tone_mean,if_neg h,mul_zero] at q
  rw [whole,if_neg h,Rat.cast_zero]
  exact q

theorem cut_total : cut Set.univ = total := by
  funext i
  obtain ⟨⟨j,a⟩,rfl⟩ := index88.surjective i
  rw [cut_point MeasurableSet.univ,preimage_univ,Measure.restrict_univ,signal_mean]
  simp only [total,Equiv.symm_apply_apply]

theorem signal_bound (j : Fin 22) (h : Fin 4) (R : Frame) : |signal j h R| ≤ 1 := by
  rw [signal,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
    (height_abs j (Hats.height R))

theorem signal_product_int (j k : Fin 22) (a b : Fin 4) :
    Integrable (fun R => signal j a R * signal k b R) uniform := by
  refine Integrable.of_bound ((signal_int j a).aestronglyMeasurable.mul
    (signal_int k b).aestronglyMeasurable) 1 (ae_of_all _ fun R => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (signal_bound k b R)).trans
    (signal_bound j a R)

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
