import N18.Radial.ChartMidModel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate

namespace Whole

variable {k m : ℕ} (w : Site) (F : Factor k m)

theorem weighted (i j : Fin k) :
    ((sumI fun a => Mat.read F.U a i *
      sumI fun b => G a b * Mat.read F.U b j:ℤ):ℝ) =
      Moment.image moment (shellReal (Mat.read F.U)) i j * (36000*(priceUnit:ℝ)^2) := by
  simp only [sumI_eq,Int.cast_sum,Int.cast_mul,G_eq,Moment.image,shellReal,price,
    Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  have e := price_pos
  field_simp

theorem row_eq (i : Fin k) :
    ((F.rowValues (data w)).get i:ℝ) =
      (∑ j, |Moment.image moment (split w F).U i j|) * (36000*(priceUnit:ℝ)^2) := by
  have d : 0 ≤ 36000*(priceUnit:ℝ)^2 := by positivity
  simp only [Factor.rowValues,data,Fast.cache_ok,Mat.read_save,sumI_eq,Int.cast_sum,
    mag_cast,split,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  have e := weighted F i j
  simp only [sumI_eq,Int.cast_sum] at e
  rw [e,abs_mul,abs_of_nonneg d]

theorem diff_coord (j : Fin k) :
    ((sumI fun i => Mat.read F.U i j * (z i*priceUnit - 2*zden*F.b.get i):ℤ):ℝ) =
      pull (split w F).U (Moment.center total (split w F).b) j * (2*zden*(priceUnit:ℝ)^2) := by
  simp only [sumI_eq,Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,z_eq,
    Moment.pull,split,Moment.center,shellReal,price,Finset.sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  have e := price_pos
  field_simp

theorem diff_eq :
    (F.diffSq (data w):ℝ) =
      normSq (pull (split w F).U (Moment.center total (split w F).b)) * Factor.radScale := by
  simp only [Factor.diffSq,data,Fast.cache_ok,sumI_eq,Int.cast_sum,Int.cast_pow,normSq,
    Finset.sum_mul,Factor.radScale,Int.cast_mul,Int.cast_ofNat]
  apply sum_congr rfl
  intro j _
  have e := diff_coord w F j
  simp only [sumI_eq,Int.cast_sum,Int.cast_mul] at e
  rw [e,mul_pow]

end Whole

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
