import N18.Radial.MeshTangent

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real

structure Ends (a b u v : ℝ) : Prop where
  strict : a < b
  cases : (u=a ∧ v=b) ∨ (u=b ∧ v=a)

namespace Ends
variable {a b u v : ℝ} (h : Ends a b u v)
include h

theorem range {t : ℝ} (ht : t ∈ Icc a b) : arm u v t ∈ Icc (0:ℝ) 1 := by
  have hp := sub_pos.mpr h.strict
  unfold arm
  rcases h.cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨div_nonneg (sub_nonneg.mpr ht.2) hp.le,
      (div_le_one hp).mpr (sub_le_sub_left ht.1 _)⟩
  · rw [← neg_div_neg_eq,neg_sub,neg_sub]
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hp.le,
      (div_le_one hp).mpr (sub_le_sub_right ht.2 _)⟩

theorem norm {t : ℝ} (ht : t ∈ Icc a b) : |arm u v t| ≤ 1 := by
  rw [abs_of_nonneg (h.range ht).1]
  exact (h.range ht).2

theorem mean : (∫ t in a..b, arm u v t) = (b-a)/2 := by
  simp only [arm]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    (f := fun _ : ℝ => v) (g := fun t : ℝ => t)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,integral_id]
  have hd : v ≠ u := by rcases h.cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith [h.strict]
  rw [div_eq_iff (sub_ne_zero.mpr hd)]
  rcases h.cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring

theorem limit (hl : Latitude a b) :
    (∫ t in a..b, arm u v t * cos t) ≤ cap u v := by
  have hu : u ∈ Icc (0:ℝ) span := by
    rcases h.cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hl.lo,hl.ord.trans hl.hi⟩
    · exact ⟨hl.lo.trans hl.ord,hl.hi⟩
  have w := intervalIntegral.integral_mono_on (μ := volume) hl.ord
    (((arm_cont u v).mul continuous_cos).intervalIntegrable _ _)
    (((arm_cont u v).mul (linear_cont u)).intervalIntegrable _ _)
    (fun _ ht => mul_le_mul_of_nonneg_left
      (tangent ⟨hl.lo.trans ht.1,ht.2.trans hl.hi⟩ hu) (h.range ht).1)
  refine w.trans_eq ?_
  simp only [Pi.mul_apply]
  have hab := h.strict
  rcases h.cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [arm_linear hab.ne,cap,abs_of_pos (sub_pos.mpr hab)]
    ring
  · rw [intervalIntegral.integral_symm,arm_linear hab.ne',cap,abs_of_neg (sub_neg.mpr hab)]
    ring

end Ends
end Mesh
end
end N18.Interpolation.LabelLaw.Ball
