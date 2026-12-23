import N18.Radial.MeshArms
import N18.Radial.MeshRectangle

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real N18.Interpolation.LabelLaw.Ball.Offers

structure Tile where
  a : ℝ
  b : ℝ
  d : ℝ
  e : ℝ
  lat : Latitude a b
  lon₀ : 0 ≤ d
  lon₁ : e ≤ π
  vert : a < b
  horiz : d < e

structure Corner where
  box : Tile
  u : ℝ
  v : ℝ
  w : ℝ
  y : ℝ
  vertical : Ends box.a box.b u v
  horizontal : Ends box.d box.e w y

namespace Corner
variable (p : Corner)

def coeff (R : Frame) :=
  (Ioc (sin p.box.a) (sin p.box.b)).indicator (fun z => arm p.u p.v (arcsin z)) (Hats.height R) *
  (Ioc p.box.d p.box.e).indicator (arm p.w p.y) (longitude R)

def limit := cap p.u p.v * ((p.box.e-p.box.d)/2/π)

theorem coeff_mean : (∫ R, p.coeff R ∂uniform) ≤ p.limit := by
  unfold coeff limit
  rw [rectangle p.box.lat p.box.lon₀ p.box.lon₁ p.box.horiz.le
    (arm_cont _ _) (arm_cont _ _) (fun _ ht => p.vertical.norm ht)
    (fun _ ht => p.horizontal.norm ht),p.horizontal.mean]
  exact mul_le_mul_of_nonneg_right (p.vertical.limit p.box.lat)
    (div_nonneg (div_nonneg (sub_nonneg.mpr p.box.horiz.le) (by norm_num)) pi_pos.le)

theorem coeff_meas : Measurable p.coeff :=
  ((((arm_cont p.u p.v).comp continuous_arcsin).measurable.indicator measurableSet_Ioc).comp
    Hats.height_cont.measurable).mul
    (((arm_cont p.w p.y).measurable.indicator measurableSet_Ioc).comp longitude_meas)

theorem coeff_range (R : Frame) : p.coeff R ∈ Icc (0:ℝ) 1 := by
  unfold coeff
  by_cases h : Hats.height R ∈ Ioc (sin p.box.a) (sin p.box.b)
  · rw [indicator_of_mem h]
    have h₀ : -(π/2) ≤ p.box.a := by linarith [p.box.lat.lo,pi_pos]
    have hm := arcsin_le_arcsin h.1.le
    have hn := arcsin_le_arcsin h.2
    rw [arcsin_sin h₀ (p.box.lat.ord.trans p.box.lat.hi)] at hm
    rw [arcsin_sin (h₀.trans p.box.lat.ord) p.box.lat.hi] at hn
    have u := p.vertical.range ⟨hm,hn⟩
    by_cases k : longitude R ∈ Ioc p.box.d p.box.e
    · rw [indicator_of_mem k]
      have v := p.horizontal.range ⟨k.1.le,k.2⟩
      exact ⟨mul_nonneg u.1 v.1,(mul_le_of_le_one_right u.1 v.2).trans u.2⟩
    · rw [indicator_of_notMem k,mul_zero]
      exact ⟨le_rfl,zero_le_one⟩
  · rw [indicator_of_notMem h,zero_mul]
    exact ⟨le_rfl,zero_le_one⟩

theorem coeff_int : Integrable p.coeff uniform := by
  refine Integrable.of_bound p.coeff_meas.aestronglyMeasurable 1 (ae_of_all _ fun R => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (p.coeff_range R).1]
  exact (p.coeff_range R).2

theorem column_mean (s b : Bool) :
    (∫ x, columnValue s b p.coeff x ∂tableLaw) ≤ p.limit := by
  have h := column_integral s b p.coeff_int MeasurableSet.univ
  simp only [setIntegral_univ,preimage_univ] at h
  exact h.le.trans p.coeff_mean

end Corner
end Mesh
end
end N18.Interpolation.LabelLaw.Ball
