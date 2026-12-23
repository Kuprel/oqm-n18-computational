import N18.Radial.ChartTinyBudget

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Schur Bank Threshold N18.Interpolation.LabelLaw.Ball.Offers


section Linear
variable {I : Type} [Fintype I] {K : I → I → ℝ}

theorem quote_mono {x y : I → ℝ}
    (hk : ∀ i j, 0 ≤ K i j) (h : ∀ j, x j ≤ y j) (i : I) :
    quote K x i ≤ quote K y i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hk i j)

theorem quote_add (K : I → I → ℝ) (x y : I → ℝ) (i : I) :
    quote K (x+y) i = quote K x i + quote K y i := by
  simp only [quote,Pi.add_apply,mul_add,sum_add_distrib]

theorem quadratic_add (hs : ∀ i j, K i j = K j i) (x y : I → ℝ) :
    quadratic K (x+y) =
      quadratic K x + quadratic K y + 2*∑ i, quote K y i * x i := by
  have flip : (∑ i, ∑ j, K i j * y i * x j) = ∑ i, quote K y i * x i := by
    rw [sum_comm]
    simp only [quote,sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  rw [two_mul,← flip]
  conv_rhs => rhs; rhs; rw [flip]
  simp only [quadratic,quote,sum_mul,Pi.add_apply,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
end Linear

theorem bill_mono {v w : Axis → ℝ} (h : ∀ i, v i ≤ w i) (x : Table) :
    bill mark v x ≤ bill mark w x :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (mark_nn i x)

theorem masses_mono {A B : Set Table} (h : A ⊆ B) (i : Axis) :
    masses A i ≤ masses B i :=
  setIntegral_mono_set (mark_int i).integrableOn (ae_of_all _ (mark_nn _))
    (ae_of_all _ fun _ hg => h hg)

theorem masses_split {A B : Set Table} (hb : MeasurableSet B) (h : B ⊆ A) :
    masses A = masses B + masses (A \ B) := by
  funext i
  unfold masses totals
  rw [Pi.add_apply,setIntegral_sdiff hb (mark_int i).integrableOn h]
  ring

variable {A B : Set Table} {d : Table → ℝ} {K : Rates}

/-- Drop a chosen subset of the three secondary labels. All effects of
that subset on the remaining problem can be paid by one vector of
feature prices. -/
theorem Obstruction.precharge (ha : Obstruction K d A)
    (hs : ∀ i j, K i j = K j i) (hi : Integrable d tableLaw)
    (hb : MeasurableSet B) (sub : B ⊆ A) (hd : 0 ≤ ∫ x in A \ B, d x ∂tableLaw)
    (free : quadratic K (masses (A \ B)) = 0)
    {v : Axis → ℝ} (hv : ∀ i, quote K (masses (A \ B)) i ≤ v i) :
    Obstruction K (fun x => d x - bill mark v x) B := by
  have hp := Set.preimage_mono (f := northTag) sub
  refine ⟨hb,?_,(measureReal_mono hp).trans ha.mass,?_,?_⟩
  · exact (setIntegral_mono_set NorthSize.weight_int.integrableOn
      (ae_of_all _ NorthSize.weight_nn) (ae_of_all _ fun _ h => hp h)).trans ha.size
  · have h := ha.bad
    rw [masses_split hb sub,quadratic_add hs,free] at h
    rw [setIntegral_sdiff hb hi.integrableOn sub] at hd
    rw [integral_sub hi.integrableOn (bill_int mark_int v).integrableOn,
      bill_integral mark_int]
    have hx : (∑ i, quote K (masses (A \ B)) i * masses B i) ≤
        ∑ i, v i * totals tableLaw mark B i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hv i) (masses_nn _ _)
    linarith only [hd,h,hx]
  · intro x hx
    have he := ha.active x (sub hx)
    rw [masses_split hb sub] at he
    simp only [bill,quote_add,mul_add,sum_add_distrib] at he
    have hq := bill_mono hv x
    unfold bill at hq ⊢
    linarith only [he,hq]

theorem Obstruction.restrictTo (ha : Obstruction K d A) {v : Axis → ℝ}
    (hv : ∀ i, quote K (masses A) i ≤ v i) :
    A ⊆ {x | d x ≤ bill mark v x} := by
  intro x hx
  exact (ha.active x hx).trans (bill_mono hv x)

theorem Obstruction.bound (ha : Obstruction K d A)
    {v m : Axis → ℝ} (hv : ∀ i, quote K (masses A) i ≤ v i)
    (hm : ∀ i, masses {x | d x ≤ bill mark v x} i ≤ m i) (i : Axis) :
    masses A i ≤ m i :=
  (masses_mono (ha.restrictTo hv) i).trans (hm i)


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
