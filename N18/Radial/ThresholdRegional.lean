import N18.Radial.ThresholdCanonical
import N18.Radial.ThresholdEven

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Threshold
open N18.Interpolation.LabelLaw.Ball.Offers

def region (d : Table → ℝ) (w : Even) :=
  {R | d (northTag R) ≤ field (full w) R}

theorem region_meas {d : Table → ℝ} (hd : Measurable d) (w : Even) :
    MeasurableSet (region d w) := by
  have hv : Measurable (field (full w)) :=
    Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.mul ((nodes i.1).feature_meas i.2)
  exact measurableSet_le (hd.comp (tag_meas true true)) hv

theorem mirror_align {u : Direction} (hu : u.y = 0) : Align u u mirror :=
  ⟨mirror_axial,rfl,fun R => by simp [lateral,hu,mirror_east]⟩

theorem even_witness {f : Pair → ℝ} (hf : HasWaves f) (hL : Invariant mirror f)
    {d : Table → ℝ} (hi : Integrable d tableLaw) (hm : Measurable d)
    (hd : ∀ x, d (liftFrame mirror x) = d x)
    {A : Set Table} (hA : MeasurableSet A) :
    ∃ (v : Even) (C : Set Table), MeasurableSet C ∧ northTag ⁻¹' C = region d v ∧
      (∫ x in A ×ˢ A, f x ∂reference) - (∫ x in A, d x ∂tableLaw) ≤
      (∫ x in C ×ˢ C, f x ∂reference) - ∫ x in C, d x ∂tableLaw := by
  have k := (masked_pos hf.toPositive).kernel
  have sym : Symmetry tableLaw (masked f) d (liftFrame mirror) :=
    ⟨mirror_table,lift_law mirror,hd,hL.mask⟩
  obtain ⟨B,hB,hs,he⟩ := reflect_improve sym k hm hi hA
  obtain ⟨v,hv⟩ := exposure_field hf hB
  have hc := next_meas k hm B
  refine ⟨keep v,_,hc,?_,?_⟩
  · ext R
    have hr : exposure tableLaw (masked f) B (northTag (mirror*R)) =
        exposure tableLaw (masked f) B (northTag R) :=
      reflect_exposure sym k hB hs (northTag R)
    have hv' : exposure tableLaw (masked f) B (northTag R) = field (full (keep v)) R := by
      linarith only [hr,hv R,hv (mirror*R),compress v R]
    simp only [region,nextSet,mem_preimage,mem_ofPred_eq,hv']
  · rw [value,value,cross_eq f hA,cross_eq f hc] at he
    exact he

theorem even_test {f : Pair → ℝ} (hf : HasWaves f)
    (hs : ∀ L : Frame, Axial L → Invariant L f)
    {D : Direction → Table → ℝ} (hD : Covariant D) (hi : ∀ u, Integrable (D u) tableLaw)
    (test : ∀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (w : Even) (C : Set Table),
      MeasurableSet C → northTag ⁻¹' C = region (D (tilt t ht)) w →
      (∫ x in C ×ˢ C, f x ∂reference) ≤ ∫ x in C, D (tilt t ht) x ∂tableLaw) :
    ∀ u, Bound f (D u) := by
  refine canonical hf.toPositive hs hD ?_
  intro t ht A hA
  have ha : Align (tilt t ht) (tilt t ht) mirror := mirror_align rfl
  obtain ⟨w,C,hC,hv,he⟩ := even_witness hf (hs _ mirror_axial)
    (hi _) (hD.meas _) (hD.transport ha) hA
  exact sub_nonpos.mp (he.trans (sub_nonpos.mpr (test t ht w C hC hv)))

end Threshold

end
end N18.Interpolation.LabelLaw.Ball
