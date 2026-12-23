import N18.Radial.ChartTinyCharged

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Schur Bank Threshold N18.Interpolation.LabelLaw.Ball.Offers


/-- The strip price at a given feature bound, with the ambient
domain D supplied by any earlier restrictions. -/
def sublevel (D : Set Table) (d : Table → ℝ) (v : Axis → ℝ) :=
  {x | x ∈ D ∧ d x ≤ bill mark v x}

def Charges (D : Set Table) (v : Axis → ℝ) := ∀ i, Major D (mark i) (v i)

section Ray
variable {I : Type} [Fintype I]

def ray (u w : I → ℝ) (t : ℝ) (i : I) := u i + t*w i

theorem barrier {x u w : I → ℝ} {a : ℝ} (hw : ∀ i, 0 < w i)
    (step : ∀ t, a < t → (∀ i, x i ≤ ray u w t i) → ∀ i, x i < ray u w t i) :
    ∀ i, x i ≤ ray u w a i := by
  intro i
  by_contra! h
  let : Nonempty I := ⟨i⟩
  obtain ⟨j,_,hj⟩ := exists_max_image Finset.univ
    (fun k => (x k-u k)/w k) univ_nonempty
  let t := (x j-u j)/w j
  have hu (k : I) : x k ≤ ray u w t k := by
    have g : x k-u k ≤ t*w k := (div_le_iff₀ (hw k)).mp (hj k (mem_univ _))
    exact sub_le_iff_le_add'.mp g
  have ht : a < t := by
    have g : a*w i < x i-u i := by
      unfold ray at h
      linarith only [h]
    exact ((lt_div_iff₀ (hw i)).mpr g).trans_le (hj i (mem_univ _))
  have e := step t ht hu j
  rw [ray,show t*w j = x j-u j from div_mul_cancel₀ _ (hw j).ne'] at e
  linarith only [e]

theorem barrier_segment {x u w : I → ℝ} {a b : ℝ} (hw : ∀ i, 0 < w i)
    (top : ∀ i, x i ≤ ray u w b i)
    (step : ∀ t ∈ Ioc a b, (∀ i, x i ≤ ray u w t i) → ∀ i, x i < ray u w t i) :
    ∀ i, x i ≤ ray u w a i := by
  refine barrier hw fun t ht h i => ?_
  rcases le_or_gt t b with e|e
  · exact step t ⟨ht,e⟩ h i
  exact (top i).trans_lt (add_lt_add_right (mul_lt_mul_of_pos_right e (hw i)) _)

theorem quote_scale (K : I → I → ℝ) (v : I → ℝ) (a : ℝ) (i : I) :
    quote K (fun j => a*v j) i = a * quote K v i := by
  rw [quote,quote,mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

end Ray

namespace Obstruction
variable {A D : Set Table} {K : Rates} {d : Table → ℝ} {u w m v : Axis → ℝ}

theorem charges (h : Obstruction K d A) (hk : ∀ i j, 0 ≤ K i j)
    (inside : ∀ x ∈ A, Mesh.Interior x.1.1 → x ∈ D)
    (hv : ∀ i, quote K (masses A) i ≤ v i) (hm : Charges (sublevel D d v) m) :
    ∀ i, quote K (masses A) i ≤ quote K m i := by
  refine quote_mono hk fun i => (hm i).masses h.meas ?_
  exact fun x hx hr => ⟨inside x hx hr,h.restrictTo hv hx⟩

theorem barrier (h : Obstruction K d A) (hk : ∀ i j, 0 ≤ K i j)
    (inside : ∀ x ∈ A, Mesh.Interior x.1.1 → x ∈ D)
    (hw : ∀ i, 0 < w i) {a b : ℝ}
    (top : ∀ i, quote K (masses A) i ≤ ray u w b i)
    (test : ∀ t ∈ Ioc a b, ∃ m, Charges (sublevel D d (ray u w t)) m ∧
      ∀ i, quote K m i < ray u w t i) :
    ∀ i, quote K (masses A) i ≤ ray u w a i := by
  refine barrier_segment hw top fun t ht le i => ?_
  obtain ⟨m,hm,lt⟩ := test t ht
  exact (h.charges hk inside le hm i).trans_lt (lt i)

/-- A single positive vector caps all the retained prices in units of
the bias, including when that bias vanishes. -/
theorem forced (h : Obstruction K d A) (hk : ∀ i j, 0 ≤ K i j)
    (inside : ∀ x ∈ A, Mesh.Interior x.1.1 → x ∈ D)
    (hv : ∀ i, 0 < v i) {c : ℝ} (hc : 0 ≤ c)
    (row : ∀ i, quote K m i < v i)
    (test : ∀ t, c < t →
      Charges (sublevel D d (fun i => t*v i)) (fun i => t*m i)) :
    ∀ i, quote K (masses A) i ≤ c*v i := by
  have g : ∀ i, quote K (masses A) i ≤ ray (fun _ => 0) v c i := by
    refine Tiny.barrier hv fun t ht le i => ?_
    simp only [ray,zero_add] at le ⊢
    have a := h.charges hk inside le (test t ht) i
    rw [quote_scale] at a
    exact a.trans_lt (mul_lt_mul_of_pos_left (row i) (hc.trans_lt ht))
  simpa only [ray,zero_add] using g

theorem nonzero (h : Obstruction K d A)
    (nn : ∀ x ∈ A, Mesh.Interior x.1.1 → 0 ≤ d x) :
    ∃ i, 0 < quote K (masses A) i := by
  by_contra! hz
  have hn : 0 ≤ ∫ x in A, d x ∂tableLaw := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem h.meas,ae_restrict_of_ae Mesh.almost] with x hx hr
    exact nn x hx hr
  have q : quadratic K (masses A) ≤ 0 := by
    refine sum_nonpos fun i _ => ?_
    have z := mul_nonpos_of_nonneg_of_nonpos (masses_nn A i) (hz i)
    unfold quote at z
    rw [mul_sum] at z
    simp only [mul_assoc,mul_left_comm] at z ⊢
    exact z
  exact (mul_nonneg (by norm_num) hn).not_gt (h.bad.trans_le q)

end Obstruction

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
