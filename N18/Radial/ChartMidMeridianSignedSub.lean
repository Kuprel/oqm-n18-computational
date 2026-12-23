import N18.Radial.ChartMidMeridianSignedNorth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint.Signed
open Pole Minted Lantern



variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}

noncomputable abbrev amount (v : Lantern.Tariff) := bill mark (fun i => (v i:ℝ))

theorem amount_meas (v : Lantern.Tariff) : Measurable (amount v) :=
  Finset.measurable_fun_sum _ fun i _ => (mark_meas i).mul measurable_const

theorem restrict {v : Lantern.Tariff}
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (hp : ∀ᵐ x ∂tableLaw, x ∈ A → amount w x ≤ amount v x) :
    ∃ B ⊆ A, masses B = masses A ∧ Obstruction K (Q.residual (fun i => (v i:ℝ))) B := by
  let B := A ∩ {x | amount w x ≤ amount v x}
  have he : B =ᵐ[tableLaw] A := by
    filter_upwards [hp] with x hx
    exact propext ⟨fun h => h.1, fun h => ⟨h,hx h⟩⟩
  have sub : B ⊆ A := fun _ h => h.1
  have hm : masses B = masses A := funext fun i => setIntegral_congr_set he
  have hd (x : Table) (e : x ∈ B) :
      Q.residual (fun i => (v i:ℝ)) x ≤ Q.residual (fun i => (w i:ℝ)) x :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left e.2 Q.T.bias.1) _
  refine ⟨B,sub,hm,ha.meas.inter (measurableSet_le (amount_meas _) (amount_meas _)),
    ?_,(measureReal_mono (Set.preimage_mono (f := northTag) sub)).trans ha.mass,?_,?_⟩
  · exact (setIntegral_mono_set NorthSize.weight_int.integrableOn
      (ae_of_all _ NorthSize.weight_nn)
      (ae_of_all _ (fun _ h => Set.preimage_mono (f := northTag) sub h))).trans ha.size
  · rw [hm, setIntegral_congr_set he]
    refine lt_of_le_of_lt ?_ ha.bad
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine integral_mono_ae (Q.residual_int _).integrableOn (Q.residual_int _).integrableOn ?_
    filter_upwards [ae_restrict_mem ha.meas,ae_restrict_of_ae hp] with x hx hv
    exact hd x ⟨hx,hv hx⟩
  · rw [hm]
    exact fun x hx => (hd x hx).trans (ha.active x hx.1)

theorem replace {ws : List Lantern.Tariff}
    (h : Setup g Q.T) (hv : d.valid = true)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (listed : w ∈ ws) (off : ∀ v ∈ ws, ∀ i, Tiny.partner i → v i = 0)
    {s : Route.State} (ok : Valid Q g r d w K A s) :
    ∃ B ⊆ A, masses B = masses A ∧
      Obstruction K (Q.residual (fun i => (rebate ws (factor s.main) i:ℝ))) B := by
  apply restrict ha
  filter_upwards [Mesh.almost,Arch.roots_null Q.T root] with x hi hy
  intro hx
  by_cases hp : primary x
  · rw [root_height] at hy
    exact discounted h hv listed ok (x:=x) ⟨⟨hp,hi,
      lt_of_le_of_ne (Q.T.xi_range _).1 hy.symm,hu x hx hi hp⟩,ha.active x hx⟩
  have ha : ∀ i, Tiny.partner i → (w i:ℝ) = 0 := fun i hi => by
    rw [off w listed i hi,Rat.cast_zero]
  have hb : ∀ i, Tiny.partner i → (rebate ws (factor s.main) i:ℝ) = 0 := fun i hi => by
    rw [zero off _ i hi,Rat.cast_zero]
  exact le_of_eq ((bill_partner ha hp).trans (bill_partner hb hp).symm)

end Grid.Joint.Signed
end LatitudeBand
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
