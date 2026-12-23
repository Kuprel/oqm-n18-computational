import N18.Radial.ChartTinyArchShadePrice

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta




namespace ShadePay


open Arch.Directed

def initialPay (U : Cells) (g : Base) (P : Route) :=
  Shade.prepared U (lossesAll g P)

theorem deduct {Q : Scenario} {g : Base} {U : Cells} {K L : Bank.Rates}
    {P : Route} {A : Set Table}
    (h : Setup g Q.T) (ok : usable P = true)
    (hu : ∀ i j, K i j ≤ U i j) (hk : ∀ i j, K i j ≤ L i j)
    (hb : Cap.bound L) (hs' : ∀ i j, K i j = K j i)
    (hn' : ∀ i j, 0 ≤ K i j) (ha : Obstruction K Q.f A) :
    Obstruction K (net Q (initialPay U g P)) (A \ omitted Q.T g P) := by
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
  exact glowPay (Q := Q) h ok hu hk hb (ha.meas.diff mh) hD (by
    filter_upwards [ae_restrict_mem (ha.meas.diff mh),ae_restrict_of_ae Mesh.almost]
      with x hx hi
    exact ⟨hD _ hx,hi⟩)


end ShadePay
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
