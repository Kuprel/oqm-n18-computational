import N18.Radial.ChartMidSecond

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → V n} {G : Rect n n} {A ε : ℝ}

/-- Local Gram data are normalized by a fixed area. The coordinate sum
`w` represents the constant function on this piece. -/
structure Local (μ : Measure Ω) (f : Ω → V n) (G : Rect n n) (w : V n) (A ε : ℝ) : Prop where
  finite : Finite μ f
  products : ∀ i j, Integrable (fun x => f x i * f x j) μ
  area : 0 < A
  error : 0 ≤ ε
  entries : ∀ i j, |(∫ x, f x i * f x j ∂μ) - A*G i j| ≤ A*ε
  unity : ∀ᵐ x ∂μ, inner (f x) w = 1
  size : l1 w ≤ 2

namespace Local

variable {w : V n} (h : Local μ f G w A ε)
include h

theorem mixed (p q : V n) :
    |(∫ x, inner (f x) p * inner (f x) q ∂μ) - A * cross G p q| ≤
      A*ε*l1 p*l1 q := by
  have e (x : Ω) : inner (f x) p * inner (f x) q =
      ∑ i, ∑ j, (f x i*f x j)*(p i*q j) := by
    simp only [inner,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (h.products i j).mul_const (p i*q j)))]
  rw [l1,l1,mul_assoc (A*ε),Finset.sum_mul]
  simp only [cross,inner,act,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (h.products i j).mul_const (p i*q j))]
  simp only [integral_mul_const,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show (∫ x, f x i * f x j ∂μ)*(p i*q j) - A*(p i*(G i j*q j)) =
      ((∫ x, f x i * f x j ∂μ)-A*G i j)*(p i*q j) by ring,abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_right (h.entries i j) (by positivity : 0 ≤ |p i| * |q j|)).trans_eq
    (by ring)

end Local

end Moment
end
end N18.Interpolation.Shells
