import N18.Radial.ChartLatitudeScaleRemoval

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Vary
open Pole N18.Radial.TinyNative.Delta


variable {m : ℚ} {Q : Scenario} {g : Base} {K : Bank.Rates} {U : Cells} {P : Route}
    {A : Set Table}


def assessment (m : ℚ) (U : Cells) (g : Base) (P : Route) :=
  contract U (charge m g P)

theorem precharge (h : Setup g Q.T) (ok : usable P = true) (hu : Cap.symm K)
    (hs : ∀ i j, K i j = K j i) (hn : ∀ i j, 0 ≤ K i j)
    (hb : Cap.bound K) (hf : Fits U K) (ha : Obstruction K Q.f A) :
    Obstruction K (Q.residual (vector (assessment m U g P))) (A \ removed Q.T m g P) := by
  let D := removed Q.T m g P
  have mh := ha.meas.diff (removed_meas Q.T m g P)
  have hD (x : Table) (hx : x ∈ A \ (A \ D)) : x ∈ D :=
    by_contra fun h => hx.2 ⟨hx.1,h⟩
  have hh (i j : Axis) (hi : partner i) (hj : partner j) : K i j = 0 :=
    le_antisymm ((hb i j hj).trans_eq
      (by rw [Cap.elevation,if_neg (not_lt.mpr hi),mul_zero])) (hn i j)
  have e : Q.residual (vector (assessment m U g P)) =
      fun x => Q.f x - bill mark (fun i => Q.T.c * vector (assessment m U g P) i) x := by
    funext x
    rw [Scenario.residual,Tiny.debit,bill_scale]
  rw [e]
  refine ha.precharge hs Q.integ mh Set.sdiff_subset (integral_nonneg Q.nonneg) ?_ ?_
  · exact partner_energy hh (masses_secondary (ha.meas.diff mh)
      (fun x hx => removed_other (hD x hx)))
  intro i
  rw [assessment,quote_eq hu hs hf,← quote_scale,← Cap.twin_quote hu]
  apply quote_mono hn _ i
  intro j
  rw [← Cap.mid_total]
  apply (combined (m:=m) h ok j).integral (Cap.mid_int j).integrableOn
  filter_upwards [ae_restrict_mem (ha.meas.diff mh),ae_restrict_of_ae Mesh.almost] with x hx hi
  exact ⟨hD x hx,hi⟩

end Arch.Vary

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
