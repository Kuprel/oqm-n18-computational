import N18.Radial.ChartMidDistances

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate

namespace Whole

variable {k m : ℕ} (w : Site) (F : Factor k m)

def eigen (t : ℤ) := (t:ℝ)/(36000*(priceUnit:ℝ)^2)

theorem eigen_scale (t : ℤ) :
    ((t*4000*priceUnit^2:ℤ):ℝ) = eigen t * Factor.radScale := by
  norm_num [eigen,priceUnit,Factor.radScale,zden]
  ring

theorem radius_scale (x : ℤ) :
    (((x*(2*zden*priceUnit))^2:ℤ):ℝ) = price x ^ 2 * Factor.radScale := by
  norm_num [price,priceUnit,Factor.radScale,zden]
  ring

theorem remove_scale {h l r d : ℝ} (hd : 0 < d)
    (x : h*d + l*d ≤ r*d) (y : 4*(h*d)*(l*d) ≤ (r*d-h*d-l*d)^2) :
    h+l ≤ r ∧ 4*h*l ≤ (r-h-l)^2 := by
  constructor
  · exact le_of_mul_le_mul_right (by rw [add_mul]; exact x) hd
  · apply le_of_mul_le_mul_right _ (pow_pos hd 2)
    calc
      _ = 4*(h*d)*(l*d) := by ring
      _ ≤ _ := y
      _ = _ := by ring

def rowBound := eigen (Factor.maximum (F.rowValues (data w)))

theorem good_radius (h : F.radius (data w)) :
    Radius (split w F).U (split w F).b (price F.bound) (rowBound w F) := by
  obtain ⟨ht,hb,hi,h₁,h₂⟩ := of_decide_eq_true h
  have hd : (0:ℝ) < Factor.radScale := by norm_num [Factor.radScale,priceUnit,zden]
  have he := Int.cast_le (R:=ℝ) |>.mpr h₁
  have hg := Int.cast_le (R:=ℝ) |>.mpr h₂
  rw [Int.cast_add,diff_eq,eigen_scale,radius_scale] at he
  rw [Int.cast_mul,Int.cast_mul,Int.cast_ofNat,diff_eq,eigen_scale,Int.cast_pow,
    Int.cast_sub,Int.cast_sub,radius_scale,diff_eq,eigen_scale] at hg
  have e := remove_scale hd he hg
  have p : 0 < 36000*(priceUnit:ℝ)^2 := by norm_num [priceUnit]
  refine ⟨div_nonneg (by exact_mod_cast ht) p.le,
    div_nonneg (by exact_mod_cast hb) price_pos.le,?_,e.1,e.2⟩
  intro i
  apply (le_div_iff₀ p).mpr
  rw [← row_eq w F]
  exact Int.cast_le.mpr (hi i)

end Whole

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
