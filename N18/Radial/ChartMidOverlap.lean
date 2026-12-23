import N18.Radial.ChartMidSegment

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Chart.Lattice Real

def overlap (j k : Fin 22) := ∑ i : Fin 13, segment (z i.val) (z (i.val+1)) j k

theorem height_integral (j k : Fin 22) :
    (∫ x in Icc (0:ℝ) 1, height j x * height k x) = (overlap j k:ℝ) := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (a:=fun i => (z i:ℝ))
    (n:=13) (μ:=volume) (f:=fun x => height j x * height k x)
    (fun _ _ => ((height_cont j).mul (height_cont k)).intervalIntegrable _ _)
  rw [ends.1,ends.2,Rat.cast_zero,Rat.cast_one,← Fin.sum_univ_eq_sum_range] at h
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    ← h,overlap,Rat.cast_sum]
  exact sum_congr rfl fun i _ => height_local j k i

theorem signal_product (j k : Fin 22) (a b : Fin 4) :
    (∫ R, signal j a R * signal k b R ∂uniform) =
      (overlap j k : ℝ)*(ortho a b:ℝ) := by
  have q := Mesh.independent ((height_cont j).mul (height_cont k))
    ((tone_cont a).mul (tone_cont b)) (fun x _ => by
      simp only [Pi.mul_apply]
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (height_abs k x)).trans (height_abs j x))
    (fun x _ => by
      simp only [Pi.mul_apply]
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_cos_le_one _))
  simp only [Pi.mul_apply] at q
  rw [height_integral,tone_cross] at q
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun R => ?_)) q
  simp only [signal,Node.weight,Hats.height,height,Key.node]
  exact mul_mul_mul_comm _ _ _ _

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
