import N18.Radial.ChartTinySparse

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Schur Bank Threshold N18.Interpolation.LabelLaw.Ball.Offers


def primary (x : Table) := (x.1.2,x.2) = (true,true)

theorem catalogue_primary : ∀ i : Fin 22,
    ((catalogue i).straight,(catalogue i).positive) = (true,true) ↔ i.val < 9 := by
  decide +kernel

theorem mark_none {i : Axis} {x : Table} (hne : ¬partner i) (hx : ¬primary x) :
    mark i x = 0 := by
  have e := (catalogue_primary i.1).mpr (lt_of_not_ge hne)
  simp only [mark,feature,columnValue,e,if_neg (show _ ≠ _ from hx)]

theorem mark_secondary {i : Axis} {x : Table} (hp : partner i) (hx : primary x) :
    mark i x = 0 := by
  have e : ((catalogue i.1).straight,(catalogue i.1).positive) ≠ (true,true) :=
    mt (catalogue_primary i.1).mp (not_lt.mpr hp)
  unfold primary at hx
  simp only [mark,feature,columnValue,hx,if_neg (Ne.symm e)]

theorem bill_partner {v : Axis → ℝ} {x : Table}
    (h : ∀ i, partner i → v i = 0) (hx : ¬primary x) :
    bill mark v x = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : partner i
  · rw [h i hi,mul_zero]
  rw [mark_none hi hx,zero_mul]

theorem bill_scale (v : Axis → ℝ) (x : Table) (c : ℝ) :
    bill mark (fun i => c*v i) x = c*bill mark v x := by
  rw [bill,bill,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem masses_secondary {A : Set Table} (ha : MeasurableSet A)
    (h : ∀ x ∈ A, ¬primary x) (i : Axis) (hi : ¬partner i) : masses A i = 0 := by
  unfold masses totals
  have eq : mark i =ᵐ[tableLaw.restrict A] fun _ => (0:ℝ) := by
    filter_upwards [ae_restrict_mem ha] with x hx
    exact mark_none hi (h _ hx)
  rw [integral_congr_ae eq]
  exact integral_zero _ _

theorem partner_energy {K : Rates} (hh : ∀ i j, partner i → partner j → K i j = 0)
    {m : Axis → ℝ} (hm : ∀ i, ¬partner i → m i = 0) :
    quadratic K m = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases a : partner i
  · by_cases b : partner j
    · rw [hh i j a b,zero_mul,zero_mul]
    rw [hm j b,mul_zero]
  rw [hm i a,mul_zero,zero_mul]

def debit (d : Table → ℝ) (c : ℝ) (v : Axis → ℝ) (x : Table) := d x - c*bill mark v x

theorem debit_int {d : Table → ℝ} (hi : Integrable d tableLaw) (c : ℝ) (v : Axis → ℝ) :
    Integrable (debit d c v) tableLaw :=
  hi.sub ((bill_int mark_int v).const_mul c)

theorem debit_meas {d : Table → ℝ} (hm : Measurable d) (c : ℝ) (v : Axis → ℝ) :
    Measurable (debit d c v) :=
  hm.sub (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
    (mark_meas i).mul measurable_const))

/-- The secondary part covered by B can be paid once, before estimating
the normalized widths of all other strips. -/
theorem Obstruction.remove {A B D : Set Table} {K : Rates} {d : Table → ℝ}
    (h : Obstruction K d A) (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hh : ∀ i j, partner i → partner j → K i j = 0)
    (hi : Integrable d tableLaw) (hn : ∀ x, 0 ≤ d x)
    (hb : MeasurableSet B) (other : ∀ x ∈ B, ¬primary x)
    (sub : ∀ x ∈ A, x ∈ B → Mesh.Interior x.1.1 → x ∈ D)
    {c : ℝ} (hc : 0 ≤ c) {m v : Axis → ℝ}
    (hm : Charges D (fun i => c*m i)) (hv : ∀ i, quote K m i ≤ v i) :
    Obstruction K (debit d c v) (A \ B) := by
  have g : MeasurableSet (A \ B) := h.meas.diff hb
  have j : A \ B ⊆ A := Set.sdiff_subset
  have f : ∀ x ∈ A \ (A \ B), x ∈ B := by
    intro x hx
    exact by_contra (fun e => hx.2 ⟨hx.1,e⟩)
  have e : debit d c v = fun x => d x - bill mark (fun i => c*v i) x := by
    funext x
    rw [debit,bill_scale]
  rw [e]
  refine h.precharge hs hi g j (integral_nonneg hn) ?_ ?_
  · exact partner_energy hh (masses_secondary (h.meas.diff g) (fun x hx => other _ (f x hx)))
  intro i
  have b (k : Axis) : masses (A \ (A \ B)) k ≤ c*m k :=
    (hm k).masses (h.meas.diff g) (fun x hx => sub x hx.1 (f x hx))
  have a := quote_mono hk b i
  rw [quote_scale] at a
  exact a.trans (mul_le_mul_of_nonneg_left (hv i) hc)

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
