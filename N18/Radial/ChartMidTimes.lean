import N18.Radial.ChartMidReference

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate

namespace Whole

variable {k m : ℕ} (w : Site) (F : Factor k m)

theorem times_b (i : Fin 88) :
    ((sumI fun j => Mat.read (K w) i j*F.b.get j:ℤ):ℝ) =
      act (split w F).K (split w F).b i * ((unit:ℝ)*priceUnit) := by
  simp only [sumI_eq,Int.cast_sum,Int.cast_mul,act,Shells.inner,Finset.sum_mul,
    split,real,price]
  exact sum_congr rfl fun _ _ => by norm_num [unit,priceUnit]; ring

theorem times_total (i : Fin 88) :
    ((sumI fun j => Mat.read (K w) i j*z j:ℤ):ℝ) =
      act (split w F).K total i * ((unit:ℝ)*zden) := by
  simp only [sumI_eq,Int.cast_sum,Int.cast_mul,z_eq,act,Shells.inner,Finset.sum_mul,
    split,real]
  exact sum_congr rfl fun _ _ => by norm_num [unit,zden]; ring

theorem mass_b :
    ((sumI fun i => F.b.get i*q i:ℤ):ℝ) =
      Shells.inner (split w F).b (split w F).q * ((priceUnit:ℝ)*qden) := by
  simp only [sumI_eq,Int.cast_sum,Int.cast_mul,q_eq,Shells.inner,Finset.sum_mul,
    split,price]
  exact sum_congr rfl fun _ _ => by norm_num [priceUnit,qden]; ring

theorem pair_b :
    ((sumI fun i => F.b.get i*F.l.get i:ℤ):ℝ) =
      Shells.inner (split w F).b (split w F).l * (priceUnit:ℝ)^2 := by
  simp only [sumI_eq,Int.cast_sum,Int.cast_mul,Shells.inner,Finset.sum_mul,split,price]
  exact sum_congr rfl fun _ _ => by norm_num [priceUnit]; ring

theorem cross_b :
    ((sumI fun i => F.b.get i*(sumI fun j => Mat.read (K w) i j*F.b.get j):ℤ):ℝ) =
      cross (split w F).K (split w F).b (split w F).b * ((unit:ℝ)*priceUnit^2) := by
  rw [sumI_eq,Int.cast_sum,cross,Shells.inner,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul,times_b]
  change _ = price (F.b.get i) * _ * _
  norm_num [price,unit,priceUnit]
  ring

end Whole

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
