import N18.Radial.ChartLatitudeOriented

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Arch.Directed

/-- The price is normalized by the bias, so bounds at bias zero do
not require a division. -/
def FreeBound (T : Tilt) (K : Bank.Rates) (w : Axis → ℝ) : Prop :=
  ∀ i, Major (Arch.regular (removed T)) (billAt K i) (T.c * w i)

theorem FreeBound.charge {Q : Scenario} {K : Bank.Rates} {w : Axis → ℝ}
    (h : FreeBound Q.T K w) (hs : ∀ i j, K i j = K j i)
    (hh : ∀ i j, partner i → partner j → K i j = 0)
    {A : Set Table} (ha : Obstruction K Q.f A) :
    Obstruction K (Q.residual w) (A \ removed Q.T) := by
  let B := A \ removed Q.T
  have mb : MeasurableSet B := ha.meas.diff (removed_meas Q.T)
  have sub (x : Table) (hx : x ∈ A \ B) : x ∈ removed Q.T :=
    by_contra fun h => hx.2 ⟨hx.1,h⟩
  have eq : Q.residual w = fun x => Q.f x - bill mark (fun i => Q.T.c*w i) x := by
    funext x
    rw [Scenario.residual,debit,bill_scale]
  rw [eq]
  refine ha.precharge hs Q.integ mb Set.sdiff_subset (integral_nonneg Q.nonneg) ?_ ?_
  · exact partner_energy hh (masses_secondary (ha.meas.diff mb)
      (fun x hx => removed_other (sub x hx)))
  intro i
  rw [← billAt_integral]
  refine (h i).integral (billAt_integrable K i).integrableOn ?_
  filter_upwards [ae_restrict_mem (ha.meas.diff mb),ae_restrict_of_ae Mesh.almost] with x hx hR
  exact ⟨sub x hx,hR⟩

theorem residual_nonprimary {Q : Scenario} {v : Axis → ℝ} {x : Table}
    (hz : ∀ i, partner i → v i = 0) (ho : ¬primary x) :
    Q.residual v x = Q.f x := by
  rw [Scenario.residual,debit,bill_partner hz ho,mul_zero,sub_zero]

/-- Pay all surviving interactions at primary sites. The secondary
sites then only enter through their mass bounds. -/
theorem primary_finish {Q : Scenario} {A : Set Table} {D K : Bank.Rates}
    {v m w : Axis → ℝ} (ha : Obstruction K (Q.residual w) A)
    (hn : ∀ i j, 0 ≤ D i j) (hd : ∀ i j, K i j ≤ D i j + D j i)
    (hm : ∀ i, masses A i ≤ m i) (hv : ∀ i, Tiny.quote D m i ≤ v i)
    (hw : ∀ i, partner i → w i = 0) (hz : ∀ i, partner i → v i = 0)
    (hp : ∀ R, northTag R ∈ A → Interior R →
      bill mark v (northTag R) + Q.T.c * bill mark w (northTag R) ≤ Q.f (northTag R)) :
    False := by
  refine oriented_cap ha hn hd hm hv ?_
  intro x hx hR
  by_cases he : primary x
  · have a : x = northTag x.1.1 := by
      obtain ⟨u,v⟩ := Prod.mk.inj he
      rcases x with ⟨⟨R,s⟩,b⟩
      change s = true at u
      change b = true at v
      rw [u,v]
      rfl
    have h' := hp x.1.1 (a ▸ hx) hR
    rw [a,Scenario.residual,debit]
    exact le_sub_iff_add_le.mpr h'
  rw [residual_nonprimary hw he,bill_partner hz he]
  exact Q.nonneg _

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
