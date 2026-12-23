import N18.Radial.ChartTinyArchSurgeRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace ShoreBound
open Threshold
variable {v : ℚ} {ps : List Patch} {r : ℝ} {K : Bank.Rates} {A : Set Table}

/-- Removing only a null set leaves both the original obstruction
and its improved price bound on exactly the same sites. -/
theorem restrict_full {d : Table → ℝ} (h : Obstruction K d A) {B : Set Table}
    (hb : B ⊆ A) (hm : MeasurableSet B) (he : B =ᵐ[tableLaw] A) :
    Obstruction K d B := by
  have sub := Set.preimage_mono (f := northTag) hb
  have eq : masses B = masses A := by
    funext i
    change (∫ x in B, mark i x ∂tableLaw) = (∫ x in A, mark i x ∂tableLaw)
    rw [Measure.restrict_congr_set he]
  refine ⟨hm,?_,(measureReal_mono sub).trans h.mass,?_,?_⟩
  · exact (setIntegral_mono_set NorthSize.weight_int.integrableOn
      (ae_of_all _ NorthSize.weight_nn) (ae_of_all _ fun _ h => sub h)).trans h.size
  · rw [eq,Measure.restrict_congr_set he]
    exact h.bad
  intro x hx
  rw [eq]
  exact h.active x (hb hx)

theorem trim_null {p : Table → Prop} (hm : MeasurableSet A)
    (h : ∀ᵐ x ∂tableLaw.restrict A, p x) :
    ∃ B ⊆ A, MeasurableSet B ∧ B =ᵐ[tableLaw] A ∧ ∀ x ∈ B, p x := by
  let E := {x : Table | ¬ (x ∈ A → p x)}
  let Z := toMeasurable tableLaw E
  have hz : tableLaw Z = 0 :=
    (measure_toMeasurable E).trans (ae_iff.mp ((ae_restrict_iff' hm).mp h))
  refine ⟨A \ Z,Set.sdiff_subset,hm.diff (measurableSet_toMeasurable ..),?_,?_⟩
  · have ea : ∀ᵐ x ∂tableLaw, x ∉ Z := by
      simp only [ae_iff,not_not]
      exact hz
    filter_upwards [ea] with x hx
    exact propext ⟨fun e => e.1,fun e => ⟨e,hx⟩⟩
  rintro x ⟨ha,hb⟩
  exact not_not.mp (fun e => hb (subset_toMeasurable tableLaw E
    (show x ∈ E from fun i => e (i ha))))

theorem renew {d : Table → ℝ} (hn : ∀ i j, 0 ≤ Bank.both r ps i j)
    (hs : ∀ i j, K i j = K j i)
    (hu : ∀ i j, rule v (Bank.both r ps) i j ≤ K i j)
    (ha : Obstruction (Bank.both r ps) d A)
    (g : ∀ᵐ x ∂tableLaw.restrict A, Skewed.sheltered v x) :
    ∃ B ⊆ A, Obstruction (Bank.both r ps) d B ∧ Obstruction K d B := by
  obtain ⟨B,hb,mb,eb,pb⟩ := trim_null ha.meas g
  have ob := restrict_full ha hb mb eb
  have hg : ∀ᵐ x ∂tableLaw.restrict B, Skewed.sheltered v x := by
    rwa [Measure.restrict_congr_set eb]
  have hk (i j) := (rule_nn (v := v) hn i j).trans (hu i j)
  have e : ∀ i j, Bank.both r ps i j = Bank.both r ps j i := fun _ _ => add_comm _ _
  have h := link_kernel mark_nn mark_meas mark_int hn e
  have k := link_kernel mark_nn mark_meas mark_int hk hs
  refine ⟨B,hb,ob,ob.meas,ob.size,ob.mass,ob.bad.trans_le (support_price hn hs hu hg),?_⟩
  intro x hx
  refine (ob.active x hx).trans ?_
  unfold masses
  rw [← link_integral mark_int,← link_integral mark_int]
  refine integral_mono_ae (h.rows x).integrableOn (k.rows x).integrableOn ?_
  filter_upwards [hg] with y hy
  exact (bounded r ps (pb x hx) hy).trans (Downwind.link_mono hu x y)

end ShoreBound
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
