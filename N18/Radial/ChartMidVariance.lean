import N18.Radial.ChartMidReach

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

namespace Limit

variable {k : ℕ} (T : Block 8 (k+1)) (v : Words 8)

def vector (v : Words 8) : V 8 := fun i => real (v i)

theorem offset :
    Moment.pull (shellReal T) (vector v) 0 =
      ((Affine.ofRows T).offset v:ℝ) / ((unit:ℝ)*priceUnit) := by
  simp only [Moment.pull,shellReal,price,vector,real,Affine.offset,sumI_eq,center_eq,
      Int.cast_sum,Int.cast_mul,Finset.sum_div]
  refine sum_congr rfl fun _ _ => ?_
  rw [div_mul_div_comm,mul_comm (priceUnit:ℝ)]

theorem swap (a : Fin 8 → Fin k → ℝ) (b : V 8) :
    (∑ i, b i * ∑ j, (∑ u, a i u * a j u) * b j) =
      ∑ u, (∑ i, a i u * b i)^2 := by
  simp only [Finset.sum_mul,Finset.mul_sum,sq]
  simp_rw [show ∀ i, (∑ j, ∑ u, b i * (a i u * a j u * b j)) =
      ∑ u, ∑ j, b i * (a i u * a j u * b j) from fun _ => sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem square :
    normSq (tail (Moment.pull (shellReal T) (vector v))) =
      ((Affine.ofRows T).square v:ℝ) / ((unit:ℝ)*priceUnit)^2 := by
  simp only [Affine.square,sumI_eq,Int.cast_sum,Int.cast_mul,dot_eq]
  rw [swap (fun i u => (T i u.succ:ℝ)) (fun i => v i),Finset.sum_div,normSq]
  refine sum_congr rfl fun u _ => ?_
  rw [← div_pow,Finset.sum_div]
  congr 1
  simp only [tail,Moment.pull,shellReal,price,vector,real]
  refine sum_congr rfl fun _ _ => ?_
  rw [div_mul_div_comm,mul_comm (priceUnit:ℝ)]

end Limit

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
