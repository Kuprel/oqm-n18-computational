import N18.Radial.ChartTinyArchVanePrice

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed

def net (Q : Scenario) (p : Pair) (x : Table) :=
  Q.f x - bill mark (person p) x

theorem net_int (Q : Scenario) (p : Pair) :
    Integrable (net Q p) tableLaw :=
  Q.integ.sub (bill_int mark_int _)

theorem net_meas {Q : Scenario} (h : Measurable Q.f) (p : Pair) :
    Measurable (net Q p) :=
  h.sub (Finset.measurable_fun_sum _ fun i _ => (mark_meas i).mul measurable_const)

def start (U M : Cells) (g : Base) (P : Route) :=
  prepare U (paidOut M g P) (discarded g P)

theorem before {Q : Scenario} {g : Base} {U M : Cells} {K L : Bank.Rates}
    {P : Route} {A : Set Table}
    (h : Setup g Q.T) (ok : usable P = true)
    (hu : ∀ i j, K i j ≤ U i j) (hk : ∀ i j, K i j ≤ L i j)
    (hm : Cap.symm L) (hs : ∀ i j, L i j = L j i) (hn : ∀ i j, 0 ≤ L i j)
    (hb : Cap.bound L) (hf : Fits M L) (hs' : ∀ i j, K i j = K j i)
    (hn' : ∀ i j, 0 ≤ K i j) (ha : Obstruction K Q.f A) :
    Obstruction K (net Q (start U M g P)) (A \ omitted Q.T g P) := by
  let D := omitted Q.T g P
  have mh := ha.meas.diff (omitted_meas Q.T g P)
  have hD (x : Table) (hx : x ∈ A \ (A \ D)) : x ∈ D :=
    by_contra fun h => hx.2 ⟨hx.1,h⟩
  have hh (i j : Axis) (hi : partner i) (hj : partner j) : K i j = 0 :=
    le_antisymm (((hk i j).trans (hb i j hj)).trans_eq
      (by rw [Cap.elevation,if_neg (not_lt.mpr hi),mul_zero])) (hn' i j)
  refine ha.precharge hs' Q.integ mh Set.sdiff_subset (integral_nonneg Q.nonneg) ?_ ?_
  · exact partner_energy hh (masses_secondary (ha.meas.diff mh)
      (fun x hx => omitted_partner (hD x hx)))
  exact paid_on (Q := Q) h ok hu hk hm hs hn hf (by
    filter_upwards [ae_restrict_mem (ha.meas.diff mh),ae_restrict_of_ae Mesh.almost]
      with x hx hi
    exact ⟨hD _ hx,hi⟩)

end Directed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
