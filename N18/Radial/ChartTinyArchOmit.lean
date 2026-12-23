import N18.Radial.ChartTinyArchLoad

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


theorem charge_ok {p : Values} (h : checkCharge p = true) :
    Grounded p ∧ Alone p := by
  have h' (i : Axis) : i.1.val = 0 ∨ 9 ≤ i.1.val → TinyNative.Delta.entry p i = 0 :=
    of_decide_eq_true (every_ok h i)
  constructor
  · intro i hi j
    have e : ∀ i : Fin 9, level i = 0 → i.val = 0 := by decide +kernel
    exact h' _ (Or.inl (e i hi))
  intro i hi
  rw [vector,h' i (Or.inr hi),Rat.cast_zero]

theorem due_meas {Q : Scenario} (h : Measurable Q.f) (p : Values) :
    Measurable (due Q p) :=
  h.sub (Finset.measurable_fun_sum _ fun i _ => (mark_meas i).mul measurable_const)

variable {Q : Scenario} {g : Base} {K : Bank.Rates} {U : Cells} {P : Route}
    {A : Set Table}

def paidOut (U : Cells) (g : Base) (P : Route) :=
  contract U (TinyNative.Delta.totals (losses Native.table g (corridors P)))

theorem precharge (h : Setup g Q.T) (ok : usable P = true) (hu : Cap.symm K)
    (hs : ∀ i j, K i j = K j i) (hn : ∀ i j, 0 ≤ K i j)
    (hb : Cap.bound K) (hf : Fits U K) (ha : Obstruction K Q.f A) :
    Obstruction K (due Q (paidOut U g P)) (A \ omitted Q.T g P) := by
  let D := omitted Q.T g P
  have mh := ha.meas.diff (omitted_meas Q.T g P)
  have hD (x : Table) (hx : x ∈ A \ (A \ D)) : x ∈ D :=
    by_contra fun h => hx.2 ⟨hx.1,h⟩
  have hh (i j : Axis) (hi : partner i) (hj : partner j) : K i j = 0 :=
    le_antisymm ((hb i j hj).trans_eq
      (by rw [Cap.elevation,if_neg (not_lt.mpr hi),mul_zero])) (hn i j)
  refine ha.precharge hs Q.integ mh Set.sdiff_subset (integral_nonneg Q.nonneg) ?_ ?_
  · exact partner_energy hh (masses_secondary (ha.meas.diff mh)
      (fun x hx => omitted_partner (hD x hx)))
  have cov : Covered (fun _ => 0) (A \ (A \ D))
      (losses Native.table g (corridors P)) := by
    refine ⟨_,omitted_cover h ok,?_⟩
    filter_upwards [ae_restrict_mem (ha.meas.diff mh),ae_restrict_of_ae Mesh.almost]
      with x hx hi
    exact ⟨hD _ hx,hi⟩
  intro i
  rw [paidOut,quote_eq hu hs hf,← Cap.twin_quote hu]
  exact quote_mono hn cov.totals i

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
