import N18.Radial.ChartTinyArchFineLoss

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe
open Arch.Directed
set_option maxHeartbeats 550000

theorem finePay {Q : Scenario} {g a : Base} {U : Cells} {K L : Bank.Rates}
    {P : Route} {A : Set Table}
    (h : Setup a Q.T) {q : ℚ} (d : Dilation a Q.T q) (ok : usable P = true)
    (hu : ∀ i j, K i j ≤ U i j) (hk : ∀ i j, K i j ≤ L i j)
    (hb : Cap.bound L) (ha : MeasurableSet A) (ht : ∀ x ∈ A, x ∈ Floe.omitted Q.T g q P)
    (sub : ∀ᵐ x ∂tableLaw.restrict A, x ∈ regular (Floe.omitted Q.T g q P))
    (i : Axis) :
    Tiny.quote K (masses A) i ≤ person (boost q (Shade.prepared U (fineAll g a P))) i := by
  rw [boost_eq,ShadePay.person_eq]
  split
  · rw [← billAt_integral]
    exact (refineLoss h d hu ok i).integral (billAt_integrable K i).integrableOn sub
  next hi =>
    rw [mul_zero]
    have e : Cap.elevation i = 0 := by
      rw [Cap.elevation]
      split
      · have z : i.1 = 0 := Fin.ext (by omega)
        rw [z]
        norm_num [catalogue]
      rfl
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hj : partner j
    · refine mul_nonpos_of_nonpos_of_nonneg ?_ (masses_nn A j)
      exact ((hk i j).trans (hb i j hj)).trans_eq (by rw [e,mul_zero])
    rw [masses_secondary ha (fun x hx => Floe.omitted_partner (ht x hx)) j hj,mul_zero]



def finePayAt (U : Cells) (g a : Base) (P : Route) :=
  Shade.prepared U (fineAll g a P)

theorem fineDeduct {p : Arch.Directed.Pair} {Q : Scenario} {g a : Base} {U : Cells} {K L : Bank.Rates}
    {P : Route} {A : Set Table}
    (h : Setup a Q.T) {q : ℚ} (d : Dilation a Q.T q) (ok : usable P = true)
    (hu : ∀ i j, K i j ≤ U i j) (hk : ∀ i j, K i j ≤ L i j)
    (hb : Cap.bound L) (hs' : ∀ i j, K i j = K j i)
    (hn' : ∀ i j, 0 ≤ K i j) (hh : ∀ i, person (finePayAt U g a P) i ≤ person p i) (ha : Obstruction K Q.f A) :
    Obstruction K (net Q (boost q p)) (A \ Floe.omitted Q.T g q P) := by
  let D := Floe.omitted Q.T g q P
  have mh := ha.meas.diff (Floe.omitted_meas Q.T g q P)
  have hD (x : Table) (hx : x ∈ A \ (A \ D)) : x ∈ D :=
    by_contra fun h => hx.2 ⟨hx.1,h⟩
  have hzero (i j : Axis) (hi : partner i) (hj : partner j) : K i j = 0 :=
    le_antisymm (((hk i j).trans (hb i j hj)).trans_eq
      (by rw [Cap.elevation,if_neg (not_lt.mpr hi),mul_zero])) (hn' i j)
  refine ha.precharge hs' Q.integ mh Set.sdiff_subset (integral_nonneg Q.nonneg) ?_ ?_
  · exact partner_energy hzero (masses_secondary (ha.meas.diff mh)
      (fun x hx => Floe.omitted_partner (hD x hx)))
  intro i
  refine (finePay (Q := Q) h d ok hu hk hb (ha.meas.diff mh) hD (by
    filter_upwards [ae_restrict_mem (ha.meas.diff mh),ae_restrict_of_ae Mesh.almost]
      with x hx hi
    exact ⟨hD _ hx,hi⟩) i).trans ?_
  rw [boost_eq,boost_eq]
  exact mul_le_mul_of_nonneg_left (hh i) (Rat.cast_nonneg.mpr d.pos.le)


end Floe

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
