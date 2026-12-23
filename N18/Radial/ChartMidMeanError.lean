import N18.Radial.ChartMidCosineError
import N18.Radial.ChartMidProducts

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


theorem Spectrum.finsum {ι : Type} {N : ℕ} {f : ι → ℝ → ℝ}
    (h : ∀ i, Spectrum N (f i)) (s : Finset ι) :
    Spectrum N (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Spectrum.const (N:=N) 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a).sum ih

namespace Rule
open Real

variable {n N : ℕ} {J : Rule n} {f : ℝ → ℝ} {M H r : ℝ}

def approx (J : Rule n) (f : ℝ → ℝ) (m r : ℝ) := J.sample (panel f m r)

def mean (f : ℝ → ℝ) (m r : ℝ) := (∫ x in m-r..m+r, f x)/(2*r)

theorem approx_bound (hJ : J.Valid) (hb : ∀ x, |f x| ≤ M) (m r : ℝ) :
    |J.approx f m r| ≤ M := by
  refine abs_sample hJ fun x _ => ?_
  rw [panel,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    ((abs_add_le _ _).trans ((add_le_add (hb _) (hb _)).trans_eq (by ring)))

theorem approx_spectrum {f : ℝ → ℝ → ℝ} (h : ∀ y, Spectrum N (fun x => f x y))
    (J : Rule n) (m r : ℝ) : Spectrum N (fun x => J.approx (f x) m r) := by
  unfold approx sample panel
  refine Spectrum.finsum (f:=fun i x => (J.weight i:ℝ) *
    ((f x (m+r*J.node i) + f x (m-r*J.node i))/2)) ?_ _
  intro i
  apply Spectrum.times
  simp only [div_eq_inv_mul]
  exact ((h _).sum (h _)).times _

theorem mean_error {H : ℚ} (hJ : J.Valid) (hr : 0 < r) (h : (N:ℝ)*r ≤ H)
    (hH : H ≤ 6) (hf : Spectrum N f) (hb : ∀ x, |f x| ≤ M) (m : ℝ) :
    |mean f m r - J.approx f m r| ≤ (N+1:ℝ)*(2*M*(J.tolerance H:ℝ)) := by
  rw [mean,split_panel hf.cont,mul_div_cancel_left₀ _ (by positivity : 2*r ≠ 0)]
  exact panel_error hJ hr.le h hH hf hb

end Rule

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
