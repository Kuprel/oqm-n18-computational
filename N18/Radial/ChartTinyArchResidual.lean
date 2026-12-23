import N18.Radial.ChartTinyArchDamage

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

open Finset
variable {p r v : Axis → ℝ} {K : Bank.Rates} {A : Set Table} {d : Table → ℝ}

theorem by_residual (bad : 2*(∫ x in A, d x ∂tableLaw) < quadratic K v)
    (hv : ∀ i, 0 ≤ v i) (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i)
    (row : ∀ i, quote K r i ≤ p i)
    {g : Axis → Table → ℝ}
    (hg : ∀ i, Integrable (g i) tableLaw) (hd : Integrable d tableLaw)
    (paid : ∀ᵐ x ∂tableLaw.restrict A, (∑ i, p i * g i x) ≤ d x)
    (test : ∀ i (a : ℝ), 0 ≤ a → 2*(a*v i - ∫ x in A, g i x ∂tableLaw) ≤ r i*a^2) : False := by
  let m (i : Axis) := ∫ x in A, g i x ∂tableLaw
  have hsq (i : Axis) : v i ^ 2 ≤ r i*(2*m i) := by
    let a := v i/r i
    have he : a*r i = v i := div_mul_cancel₀ _ (hr i).ne'
    have h := test i a (div_nonneg (hv i) (hr i).le)
    rw [← he] at h ⊢
    change 2*(a*(a*r i)-m i) ≤ _ at h
    linarith only [mul_le_mul_of_nonneg_right h (hr i).le]
  have hn (i : Axis) : 0 ≤ 2*m i :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hsq i)) (hr i)
  have hrow (i : Axis) : (∑ j, K i j * ((r j / p j) * p j)) ≤ p i := by
    simp_rw [div_mul_cancel₀ _ (hp _).ne']; exact row i
  have hsq' (i : Axis) : v i^2 ≤ (r i/p i)*(p i*(2*m i)) := by
    rw [← mul_assoc,div_mul_cancel₀ _ (hp i).ne']
    exact hsq i
  refine bad.not_ge ((Schur.weighted hk hs hp (fun i => div_nonneg (hr i).le (hp i).le)
    (fun i => mul_nonneg (hp i).le (hn i)) hsq' hrow).trans ?_)
  have hi (i : Axis) (_ : i ∈ (univ : Finset Axis)) :
      Integrable (fun x => p i * g i x) (tableLaw.restrict A) :=
    ((hg i).const_mul (p i)).integrableOn
  have h := integral_mono_ae (integrable_finsetSum _ hi) hd.integrableOn paid
  rw [integral_finsetSum _ hi] at h
  simp only [integral_const_mul] at h
  rw [show (∑ i, p i*(2*m i)) = 2*(∑ i, p i*m i) by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _]
  exact mul_le_mul_of_nonneg_left h (by norm_num)
end Credit

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
