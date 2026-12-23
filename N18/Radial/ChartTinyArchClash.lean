import N18.Radial.ChartTinyArchResidual

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Credit
open TinyNative.Delta.Reserve

open Cap (twin swap)
variable {w p r u : Axis → ℝ} {d : Table → ℝ} {A B : Set Table} {K : Bank.Rates}

theorem clash
    (bad : 2*(∫ x in A, d x ∂tableLaw) < quadratic K (residual (twin (masses A)) u))
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hw : ∀ i, 0 < w i) (he : ∀ i, w (swap i) = w i)
    (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i)
    (row : ∀ i, quote K (fun j => p j * r j) i ≤ p i * w i)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (sub : ∀ᵐ x ∂tableLaw.restrict A, x ∈ B) (hn : ∀ x ∈ B, 0 ≤ d x)
    (test : ∀ i (a : ℝ), 0 ≤ a → Major B (balance w d i a) (r i*a^2/2 + a*u i)) :
    False := by
  let g (i : Axis) (x : Table) := portion w d i x / p i
  have ig (i : Axis) : Integrable (g i) tableLaw := (portion_int hw hd hi i).div_const _
  refine by_residual bad (fun _ => le_max_left ..) hk hs (fun i => mul_pos (hp i) (hw i))
    (fun i => mul_pos (hp i) (hr i)) row ig hi ?_ ?_
  · filter_upwards [sub] with x hx
    exact portion_sum he hp (hn x hx)
  intro i a ha
  have hc (q : ℝ) (hq : 0 ≤ q) :
      q*twin (masses A) i - (∫ x in A, portion w d i x ∂tableLaw) ≤ r i*q^2/2 + q*u i := by
    have h := (test i q hq).integral (((Cap.mid_int _).const_mul _).sub
      (portion_int hw hd hi _)).integrableOn sub
    simp only [balance] at h
    rw [integral_sub ((Cap.mid_int _).const_mul _).integrableOn
      (portion_int hw hd hi _).integrableOn,integral_const_mul,Cap.mid_total] at h
    exact h
  unfold g
  rw [integral_div]
  apply le_of_mul_le_mul_right _ (hp i)
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ (hp i).ne']
  unfold residual
  rcases le_total 0 (twin (masses A) i-u i) with h|h
  · rw [max_eq_right h]
    linarith only [hc (a*p i) (mul_nonneg ha (hp i).le)]
  rw [max_eq_left h]
  linarith only [hc 0 le_rfl,mul_nonneg (mul_nonneg (mul_pos (hp i) (hr i)).le
    (sq_nonneg a)) (hp i).le]

end Credit

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
