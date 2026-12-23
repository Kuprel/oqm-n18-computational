import N18.Radial.MeshSurface

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real Hats N18.Interpolation.LabelLaw.Ball.Offers

structure Point where
  s : Bool
  b : Bool
  l : ℝ
  m : ℝ
  r : ℝ
  a : ℝ
  u : ℝ
  v : ℝ
  row : Knots l m r
  col : Knots a u v

namespace Point
variable (p : Point)

def basis (R : Frame) :=
  along p.l p.m p.r (latitude R) * across p.a p.u p.v (longitude R)

def f := columnValue p.s p.b p.basis

def mass := area p.l p.m p.r * ((p.v-p.a)/2)

theorem bound (R : Frame) : 0 ≤ p.basis R ∧ p.basis R ≤ 1 := by
  have u := hat_range p.row (latitude R / span)
  have v := hat_range p.col (longitude R / π)
  exact ⟨mul_nonneg u.1 v.1,(mul_le_of_le_one_left v.1 u.2).trans v.2⟩

theorem integrable : Integrable p.basis uniform := by
  have h : Measurable p.basis := ((along_cont _ _ _).comp latitude_cont).measurable.mul
    ((across_cont _ _ _).measurable.comp longitude_meas)
  refine Integrable.of_bound h.aestronglyMeasurable 1 (ae_of_all _ fun R => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (p.bound R).1]
  exact (p.bound R).2

theorem f_int : Integrable p.f tableLaw := column_integrable _ _ p.integrable

theorem f_nn (x : Table) : 0 ≤ p.f x := by
  unfold f columnValue
  split
  · exact (p.bound _).1
  · exact le_rfl

theorem f_mean : (∫ x, p.f x ∂tableLaw) = p.mass := by
  have h := column_integral p.s p.b p.integrable MeasurableSet.univ
  simp only [setIntegral_univ,preimage_univ] at h
  exact h.trans (basis_integral p.row p.col)
end Point

def weights {K : Type} (p : K → Point) (W : K → ℝ)
    (hW : ∀ i, 0 < W i) (hm : ∀ i, (p i).mass ≤ W i) : Weights K where
  f i := (p i).f
  upper := W
  pos := hW
  int i := (p i).f_int
  nn i := (p i).f_nn
  capacity i := (p i).f_mean.le.trans (hm i)

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
