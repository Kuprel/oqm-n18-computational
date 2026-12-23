import N18.Radial.NorthReference

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Offers

variable {E : Set Frame} {A : Set Table} {f : Table → ℝ}

def isNorth : Set Table := {x | x.1.2 = true ∧ x.2 = true}

theorem north_meas : MeasurableSet isNorth :=
  ((measurable_snd.comp measurable_fst) (measurableSet_singleton true)).inter
    (measurable_snd (measurableSet_singleton true))

/-- With northern membership fixed, all other entries can be chosen separately. -/
def best (E : Set Frame) (f : Table → ℝ) (x : Table) : ℝ :=
  if x.1.2 = true ∧ x.2 = true then E.indicator (fun R => f (northTag R)) x.1.1
  else max 0 (f x)

theorem best_integrable (hE : MeasurableSet E) (hf : Integrable f tableLaw) :
    Integrable (best E f) tableLaw := by
  rw [tableLaw,integrable_both,integrable_both,integrable_both] at hf ⊢
  refine ⟨⟨hf.1.1.indicator hE,?_⟩,⟨?_,?_⟩⟩
  · exact (integrable_zero _ _ _).sup hf.1.2
  · exact (integrable_zero _ _ _).sup hf.2.1
  · exact (integrable_zero _ _ _).sup hf.2.2

theorem best_bound (hA : MeasurableSet A) (hf : Integrable f tableLaw) :
    (∫ x in A, f x ∂tableLaw) ≤ ∫ x, best (northTag ⁻¹' A) f x ∂tableLaw := by
  rw [← integral_indicator hA]
  refine integral_mono (hf.indicator hA)
    (best_integrable ((tag_meas true true) hA) hf) ?_
  rintro ⟨⟨R,s⟩,b⟩
  by_cases hn : s = true ∧ b = true
  · rcases hn with ⟨rfl,rfl⟩
    by_cases hr : ((R,true),true) ∈ A
    · have he : R ∈ northTag ⁻¹' A := hr
      rw [indicator_of_mem hr,best,if_pos ⟨rfl,rfl⟩,indicator_of_mem he]
      exact le_rfl
    · have he : R ∉ northTag ⁻¹' A := hr
      rw [indicator_of_notMem hr,best,if_pos ⟨rfl,rfl⟩,indicator_of_notMem he]
  · rw [best,if_neg hn]
    by_cases hr : ((R,s),b) ∈ A
    · exact (indicator_of_mem hr f).le.trans (le_max_right _ _)
    · exact (indicator_of_notMem hr f).le.trans (le_max_left _ _)

theorem best_attained (hE : MeasurableSet E) (hf : Integrable f tableLaw) :
    ∃ A : Set Table, MeasurableSet A ∧ northTag ⁻¹' A = E ∧
      (∫ x in A, f x ∂tableLaw) = ∫ x, best E f x ∂tableLaw := by
  let g := hf.aestronglyMeasurable.mk f
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let S : Set Table := {x | x.1.1 ∈ E}
  have hs : MeasurableSet S := (measurable_fst.comp measurable_fst) hE
  let A := (isNorth ∩ S) ∪ (isNorthᶜ ∩ {x | 0 ≤ g x})
  have ha : MeasurableSet A := (north_meas.inter hs).union
    (north_meas.compl.inter (measurableSet_le measurable_const hg))
  refine ⟨A,ha,?_,?_⟩
  · ext R
    simp [A,S,isNorth,northTag,tag]
  rw [← integral_indicator ha]
  apply integral_congr_ae
  filter_upwards [hf.aestronglyMeasurable.ae_eq_mk] with x hx
  change f x = g x at hx
  by_cases hn : x ∈ isNorth
  · obtain ⟨⟨R,s⟩,b⟩ := x
    obtain ⟨rfl,rfl⟩ : s = true ∧ b = true := hn
    have ha' : ((R,true),true) ∈ A ↔ R ∈ E := by simp [A,S,isNorth]
    rw [best,if_pos ⟨rfl,rfl⟩]
    by_cases hr : R ∈ E
    · rw [indicator_of_mem (ha'.mpr hr),indicator_of_mem hr]
      rfl
    · rw [indicator_of_notMem (mt ha'.mp hr),indicator_of_notMem hr]
  · have e : ¬(x.1.2 = true ∧ x.2 = true) := hn
    simp only [A,mem_union,mem_inter_iff,mem_compl_iff,mem_ofPred_eq,indicator,
      hn,not_false_eq_true,false_and,true_and,false_or,best,if_neg e,← hx]
    split
    · exact (max_eq_right (by assumption)).symm
    · exact (max_eq_left (le_of_not_ge (by assumption))).symm

end Offers

end
end N18.Interpolation.LabelLaw.Ball
