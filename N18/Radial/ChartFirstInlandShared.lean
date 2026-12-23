import N18.Radial.ChartFirstInlandRapid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Endpoint
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta

variable {Q : Scenario} {g : Base} {K M : Bank.Rates} {U : Cells} {P : Route}
    {A : Set Table}

theorem largerQuote (h : ∀ i j, K i j ≤ M i j) (A : Set Table) (i : Axis) :
    Tiny.quote K (masses A) i ≤ Tiny.quote M (masses A) i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h i j) (masses_nn A j)

theorem enlarge (h : ∀ i j, K i j ≤ M i j) {f : Table → ℝ}
    (a : Obstruction K f A) : Obstruction M f A := by
  refine ⟨a.meas,a.size,a.mass,a.bad.trans_le ?_,?_⟩
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h i j) (masses_nn A i)) (masses_nn A j)
  exact fun x hx => (a.active x hx).trans (bill_mono (largerQuote h A) x)

theorem shared (h : Setup g Q.T) (ok : usable P = true) (hu : Cap.symm M)
    (hs : ∀ i j, K i j = K j i) (hn : ∀ i j, 0 ≤ K i j)
    (hb : Cap.bound K) (hf : Tiny.Pole.Fits U M)
    (ms : ∀ i j, M i j = M j i) (mn : ∀ i j, 0 ≤ M i j) (leK : ∀ i j, K i j ≤ M i j) (ha : Obstruction K Q.f A) :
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
  rw [paidOut,quote_eq hu ms hf]
  refine (largerQuote leK _ i).trans ?_
  rw [← Cap.twin_quote hu]
  exact quote_mono mn cov.totals i

end Chart.First.Inland.Endpoint
end
end N18.Interpolation.LabelLaw.Ball
