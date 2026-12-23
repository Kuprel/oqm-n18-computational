import N18.Radial.ChartMidFourier

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


/-- One nonnegative abscissa stands for both signs in a symmetric rule. -/
structure Rule (n : ℕ) where
  node : Fin n → ℚ
  weight : Fin n → ℚ

namespace Rule
open Real

variable {n k : ℕ} (J : Rule n)

def Valid :=
  (∀ i, J.node i ∈ Icc (0:ℚ) 1) ∧ (∀ i, 0 ≤ J.weight i) ∧ (∑ i, J.weight i) = 1

def sample (f : ℝ → ℝ) := ∑ i, (J.weight i:ℝ)*f (J.node i)
def error (f : ℝ → ℝ) := (∫ x in (0:ℝ)..1, f x) - J.sample f

theorem error_sum (a : Fin k → ℝ) (f : Fin k → ℝ → ℝ)
    (hc : ∀ i, Continuous (f i)) :
    J.error (fun x => ∑ i, a i * f i x) = ∑ i, a i * J.error (f i) := by
  rw [error,intervalIntegral.integral_finsetSum
    (f:=fun i x => a i * f i x) (fun i _ =>
      (continuous_const.mul (hc i)).intervalIntegrable _ _)]
  simp only [error,sample,mul_sub,sum_sub_distrib,intervalIntegral.integral_const_mul,mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem sample_mono (h : J.Valid) {f g : ℝ → ℝ} (e : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ g x) :
    J.sample f ≤ J.sample g := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (e _ ?_) (Rat.cast_nonneg.mpr (h.2.1 i))
  exact ⟨Rat.cast_nonneg.mpr (h.1 i).1,by exact_mod_cast (h.1 i).2⟩

theorem sample_const (h : J.Valid) (x : ℝ) : J.sample (fun _ => x) = x := by
  simp only [sample,← sum_mul,← Rat.cast_sum,h.2.2,Rat.cast_one,one_mul]

end Rule

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
