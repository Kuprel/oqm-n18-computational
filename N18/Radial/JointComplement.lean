import N18.Radial.JointCharge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Offers
open Phase Finset

def jointCross (r : ℝ) (ps : List Patch) (X Y : Slices) :=
  blend r (jointSum true (X true true) Y lowPairs) (jointSum false (X true true) Y ps)

def jointIncidence (r : ℝ) (ps : List Patch) (A : Set Table) :=
  jointCross r ps (slices A) (slices univ) + jointCross r ps (slices univ) (slices A)

theorem split_slices {A : Set Table} (ha : MeasurableSet A)
    (s b : Bool) {q : Node} (hq : q.valid = true) (i : Slot) :
    slices univ s b q i = slices A s b q i + slices Aᶜ s b q i := by
  simp only [slices,coordinates,preimage_univ,preimage_compl,Measure.restrict_univ]
  exact (integral_add_compl ((tag_meas s b) ha) (Node.component_int hq i)).symm

theorem split_joint {A : Set Table} (ha : MeasurableSet A) {ps : List Patch}
    (hp : ps.all Patch.check = true) (k : Bool) (Y : Slices) :
    jointSum k (slices univ true true) Y ps =
      jointSum k (slices A true true) Y ps + jointSum k (slices Aᶜ true true) Y ps ∧
    jointSum k (Y true true) (slices univ) ps =
      jointSum k (Y true true) (slices A) ps + jointSum k (Y true true) (slices Aᶜ) ps := by
  induction ps with
  | nil => simp [jointSum]
  | cons q ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    obtain ⟨l,r⟩ := ih hp.2
    obtain ⟨hu,hv,_⟩ := q.checks hp.1
    constructor
    · simp only [jointSum,l,Patch.joined,split_slices ha true true hu,add_mul,sum_add_distrib]
      ring
    · simp only [jointSum,r,Patch.joined,split_slices ha q.straight q.positive hv,
        mul_add,sum_add_distrib]
      ring

theorem split_cross {A : Set Table} (ha : MeasurableSet A) {ps : List Patch}
    (hp : ps.all Patch.check = true) (r : ℝ) (Y : Slices) :
    jointCross r ps (slices univ) Y =
      jointCross r ps (slices A) Y + jointCross r ps (slices Aᶜ) Y ∧
    jointCross r ps Y (slices univ) =
      jointCross r ps Y (slices A) + jointCross r ps Y (slices Aᶜ) := by
  obtain ⟨x,y⟩ := split_joint ha ((Bool.and_eq_true _ _).mp low_check).1 true Y
  obtain ⟨z,w⟩ := split_joint ha hp false Y
  unfold jointCross blend
  constructor
  · rw [x,z]
    ring
  · rw [y,w]
    ring

theorem compl_identity {A : Set Table} (ha : MeasurableSet A) {ps : List Patch}
    (hp : ps.all Patch.check = true) (r : ℝ) :
    coupled r ps (slices A) + jointIncidence r ps Aᶜ =
      coupled r ps (slices univ) + coupled r ps (slices Aᶜ) := by
  change jointCross r ps (slices A) (slices A) + _ =
    jointCross r ps (slices univ) (slices univ) + jointCross r ps (slices Aᶜ) (slices Aᶜ)
  unfold jointIncidence
  rw [(split_cross ha hp r (slices univ)).1, (split_cross ha hp r (slices A)).2,
    (split_cross ha hp r (slices Aᶜ)).1]
  ring


theorem dual_iff {A : Set Table} (ha : MeasurableSet A) {ps : List Patch}
    (hp : ps.all Patch.check = true) {r : ℝ} (hn : coupled r ps (slices univ) = 1)
    {d : Table → ℝ} (hd : Integrable d tableLaw) (ht : (∫ x, d x ∂tableLaw) = 1) :
    coupled r ps (slices A) ≤ (∫ x in A, d x ∂tableLaw) ↔
    coupled r ps (slices Aᶜ) ≤ jointIncidence r ps Aᶜ - ∫ x in Aᶜ, d x ∂tableLaw := by
  have h := compl_identity ha hp r
  have e := integral_add_compl ha hd
  rw [hn] at h
  rw [ht] at e
  constructor <;> intro v <;> linarith only [h,e,v]

theorem covered_mass {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100) :
    coupled (interpolation p) highPairs (slices univ) = 1 := by
  have ha : MeasurableSet (univ : Set Table) := MeasurableSet.univ
  have hm : Regular (northTag ⁻¹' (univ : Set Table)) := by
    rw [preimage_univ]
    exact ⟨MeasurableSet.univ,preimage_univ⟩
  have ht := trapped_eq h hq ha
  simp_rw [charge_eq] at ht
  rw [← coupled_eq ((Bool.and_eq_true _ _).mp high_check).1 _ ha rfl hm]
  change (∫ x in (univ : Set Table), quoteAt p (Node.coord (northTag ⁻¹' univ)) x ∂tableLaw) = 1
  rw [← ht,univ_prod_univ,Measure.restrict_univ]
  exact (plan_law h hq).2.2

end Offers

namespace Bridge
open N18.Interpolation.LabelLaw.Ball.Offers

theorem covered_mass {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 107/200) :
    coupled (t p) outerPairs (slices univ) = 1 := by
  have ha : MeasurableSet (univ : Set Table) := MeasurableSet.univ
  have hm : Regular (northTag ⁻¹' (univ : Set Table)) := by
    rw [preimage_univ]
    exact ⟨MeasurableSet.univ,preimage_univ⟩
  rw [← coupled_eq ((Bool.and_eq_true _ _).mp outer_check).1 _ ha rfl hm]
  change (∫ x in (univ : Set Table), quoteAt p (Node.coord (northTag ⁻¹' univ)) x ∂tableLaw) = 1
  rw [← trapped_eq h hq ha,univ_prod_univ,Measure.restrict_univ]
  exact (plan_law h hq).2.2

end Bridge
end
end N18.Interpolation.LabelLaw.Ball
