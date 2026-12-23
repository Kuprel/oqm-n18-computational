import N18.Radial.ChartTinyTwins

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole Finset

variable {p r c : Axis → ℝ} {K : Rates} {A : Set Table} {d : Table → ℝ}

/-- A test on the retained subset itself, using weights from the Schur
comparison. The surplus estimates may be signed and are needed only up
to the current upper mass bounds. -/
theorem paired (ha : Obstruction K d A)
    (hu : symm K) (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i)
    (row : ∀ i, quote K r i ≤ p i) (hc : ∀ i, twin (masses A) i ≤ c i)
    {g : Axis → Table → ℝ}
    (hg : ∀ i, Integrable (g i) tableLaw) (hd : Integrable d tableLaw)
    (paid : ∀ᵐ x ∂tableLaw.restrict A, (∑ i, p i * g i x) ≤ d x)
    (test : ∀ i (a : ℝ), 0 ≤ a → a*r i ≤ c i →
      2*(a*twin (masses A) i - ∫ x in A, g i x ∂tableLaw) ≤ r i*a^2) : False := by
  let m (i : Axis) := ∫ x in A, g i x ∂tableLaw
  have hsq (i : Axis) : twin (masses A) i ^ 2 ≤ r i*(2*m i) := by
    let a := twin (masses A) i/r i
    have he : a*r i = twin (masses A) i := div_mul_cancel₀ _ (hr i).ne'
    have h := test i a (div_nonneg (by rw [← mid_total]; exact integral_nonneg (mid_nn i)) (hr i).le) (he.trans_le (hc i))
    rw [← he] at h ⊢
    change 2*(a*(a*r i)-m i) ≤ _ at h
    linarith only [mul_le_mul_of_nonneg_right h (hr i).le]
  have hn (i : Axis) : 0 ≤ 2*m i :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hsq i)) (hr i)
  have hrow (i : Axis) : (∑ j, K i j * ((r j / p j) * p j)) ≤ p i := by
    simp_rw [div_mul_cancel₀ _ (hp _).ne']; exact row i
  have hsq' (i : Axis) : twin (masses A) i^2 ≤ (r i/p i)*(p i*(2*m i)) := by
    rw [← mul_assoc,div_mul_cancel₀ _ (hp i).ne']
    exact hsq i
  have bad := ha.bad
  rw [← twin_quad hu hs] at bad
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


variable {U : Cells} {m : Vector}
    (hu : symm K) (h : Fits U K) (ha : Obstruction K d A) (hc : ∀ i, twin (masses A) i ≤ Pole.spread m i)

include hu h ha hc

theorem amount_ok (i : Axis) (p : ℚ) :
    quote K (masses A) i ≤ (amount m (U i) p : ℝ) := by
  let q := max 0 p
  have hs : (∑ j : Axis, sizeFee true j.1 * twin (masses A) j) ≤ sizeLimit true :=
    (sum_twin (f := fun j => sizeFee true j.1) (fun _ => rfl) (masses A)).trans_le
      (ha.size_cut true)
  have hn (j : Axis) : 0 ≤ twin (masses A) j := by
    rw [← mid_total]; exact integral_nonneg (mid_nn j)
  have hv := knapsack hs hn hc (p := (q:ℝ)) (by exact_mod_cast (le_max_left (0:ℚ) p)) (K i)
  rw [← twin_quote hu]
  apply le_trans hv
  rw [amount,Rat.cast_add,Rat.cast_sum]
  refine le_of_eq (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_))
  · simp [q,sizeLimit]
  intro j _
  split
  · rename_i e
    simp [Pole.spread,e]
  · unfold Pole.spread
    push_cast
    rw [weight_eq,tariff_eq,h i j]
    simp [q]

theorem choose_ok (i : Axis) (ps : List ℚ) :
    quote K (masses A) i ≤ (Pole.choose m (U i) ps : ℝ) := by
  induction ps with
  | nil => exact amount_ok hu h ha hc i 0
  | cons p ps ih =>
    rw [Pole.choose,List.foldr_cons,Rat.cast_min]
    exact le_min (amount_ok hu h ha hc i p) ih

theorem ceiling_ok (i : Axis) :
    quote K (masses A) i ≤ Pole.flat (ceiling U m) i := by
  rw [Pole.flat,ceiling,cache_eq]
  refine le_trans (choose_ok hu h ha hc i (samples m (U i))) ?_
  exact_mod_cast le_largest
    (fun j : Slot => Pole.choose m (U (i.1,j)) (samples m (U (i.1,j)))) i.2


end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
