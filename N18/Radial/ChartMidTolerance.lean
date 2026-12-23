import N18.Radial.ChartMidAbsolute
import N18.Radial.ChartMidTaylor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Rule
open Real Fixed.Circle

variable {n : ℕ} (J : Rule n)

def difference (k : ℕ) : ℚ :=
  1 / (k+1:ℚ) - ∑ i, J.weight i * J.node i ^ k

def cost (H : ℚ) (k : ℕ) : ℚ :=
  |(Fixed.Circle.turn k).1| * H^k / (k.factorial:ℚ) * |J.difference k|

def tolerance (H : ℚ) := 2*rem + ∑ k : Fin 48, J.cost H k.val

theorem monomial (k : ℕ) :
    J.error (fun t => t^k) = (J.difference k:ℝ) := by
  simp [error,sample,difference,integral_pow]

theorem cost_le {H : ℚ} {u : ℝ} (hu : |u| ≤ H) (k : ℕ) :
    |coeff u k * J.error (fun t => t^k)| ≤ (J.cost H k:ℝ) := by
  rw [J.monomial,coeff,← turn_ok,realPart]
  simp only [cost,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_abs,
    abs_mul,abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k.factorial)]
  have hH := (abs_nonneg _).trans hu
  gcongr

theorem taylor_bound {H : ℚ} {u : ℝ} (hu : |u| ≤ H) :
    |J.error (taylor u)| ≤ ∑ k : Fin 48, (J.cost H k.val:ℝ) := by
  unfold taylor
  rw [J.error_sum (fun k : Fin 48 => coeff u k.val) (fun k t => t^k.val)
    (fun _ => by fun_prop)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => J.cost_le hu _)

end Rule

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
