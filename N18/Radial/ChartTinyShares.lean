import N18.Radial.ChartTinyPrecharge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Schur Bank Threshold N18.Interpolation.LabelLaw.Ball.Offers


variable {p r c : Axis → ℝ} {K : Rates} {A : Set Table} {d : Table → ℝ}

/-- A test on the retained subset itself, using weights from the Schur
comparison. The surplus estimates may be signed and are needed only up
to the current upper mass bounds. -/
theorem Obstruction.paid (ha : Obstruction K d A)
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i)
    (row : ∀ i, quote K r i ≤ p i) (hc : ∀ i, masses A i ≤ c i)
    {g : Axis → Table → ℝ}
    (hg : ∀ i, Integrable (g i) tableLaw) (hd : Integrable d tableLaw)
    (paid : ∀ᵐ x ∂tableLaw.restrict A, (∑ i, p i * g i x) ≤ d x)
    (test : ∀ i (a : ℝ), 0 ≤ a → a*r i ≤ c i →
      2*(a*masses A i - ∫ x in A, g i x ∂tableLaw) ≤ r i*a^2) : False := by
  let m (i : Axis) := ∫ x in A, g i x ∂tableLaw
  have hsq (i : Axis) : masses A i ^ 2 ≤ r i*(2*m i) := by
    let a := masses A i/r i
    have he : a*r i = masses A i := div_mul_cancel₀ _ (hr i).ne'
    have h := test i a (div_nonneg (masses_nn A i) (hr i).le) (he.trans_le (hc i))
    rw [← he] at h ⊢
    change 2*(a*(a*r i)-m i) ≤ _ at h
    linarith only [mul_le_mul_of_nonneg_right h (hr i).le]
  have hn (i : Axis) : 0 ≤ 2*m i :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hsq i)) (hr i)
  have hrow (i : Axis) : (∑ j, K i j * ((r j / p j) * p j)) ≤ p i := by
    simp_rw [div_mul_cancel₀ _ (hp _).ne']; exact row i
  have hsq' (i : Axis) : masses A i^2 ≤ (r i/p i)*(p i*(2*m i)) := by
    rw [← mul_assoc,div_mul_cancel₀ _ (hp i).ne']
    exact hsq i
  refine ha.bad.not_ge ((Schur.weighted hk hs hp (fun i => div_nonneg (hr i).le (hp i).le)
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

def share (p : Axis → ℝ) (d : Table → ℝ) (i : Axis) (x : Table) :=
  mark i x * (d x / bill mark p x)

theorem share_sum (x : Table) (hd : 0 ≤ d x) :
    (∑ i, p i * share p d i x) ≤ d x := by
  simp only [share,← mul_assoc,mul_comm (p _) (mark _ x),← sum_mul]
  change bill mark p x * _ ≤ _
  by_cases e : bill mark p x = 0
  · rw [e,zero_mul]; exact hd
  rw [mul_div_cancel₀ _ e]

theorem share_int (hp : ∀ i, 0 < p i) (hm : Measurable d) (hi : Integrable d tableLaw)
    (i : Axis) : Integrable (share p d i) tableLaw := by
  have hb : Measurable (bill mark p) :=
    Finset.measurable_fun_sum _ fun i _ => (mark_meas i).mul measurable_const
  apply (hi.abs.div_const (p i)).mono'
    ((mark_meas i).mul (hm.div hb)).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  change ‖mark i x*(d x / bill mark p x)‖ ≤ |d x| / p i
  have h : mark i x*p i ≤ bill mark p x :=
    single_le_sum (fun j _ => mul_nonneg (mark_nn j x) (hp j).le) (mem_univ i)
  have q := (mul_nonneg (mark_nn i x) (hp i).le).trans h
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mark_nn _ _),abs_div,abs_of_nonneg q]
  rcases q.eq_or_lt with e|e
  · rw [← e,div_zero,mul_zero]
    exact div_nonneg (abs_nonneg _) (hp i).le
  rw [← mul_div_assoc,div_le_div_iff₀ e (hp i)]
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (d x))]

theorem share_floor {x : Table} {i : Axis} {a : ℝ}
    (hp : ∀ i, 0 < p i) (hd : a * bill mark p x ≤ d x) :
    mark i x * a ≤ share p d i x := by
  have h : mark i x*p i ≤ bill mark p x :=
    single_le_sum (fun j _ => mul_nonneg (mark_nn j x) (hp j).le) (mem_univ i)
  rcases (mark_nn i x).eq_or_lt with e|e
  · simp [share,← e]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ ((mul_pos e (hp i)).trans_le h)).mpr hd) e.le

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
