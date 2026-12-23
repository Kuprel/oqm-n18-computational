import N18.Radial.JointComplement

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Offers
open Phase Finset

namespace Patch
variable (q : Patch) (k : Bool)

def leftValue (i : Slot) :=
  ∑ j, cell k q.a q.b q.c i j * slices univ q.straight q.positive q.v j

def incidenceAt (x : Table) :=
  (∑ i, feature true true q.u i x * q.leftValue k i) +
  ∑ i, slices univ true true q.u i *
    (∑ j, cell k q.a q.b q.c i j * feature q.straight q.positive q.v j x)

theorem incidence_sum (hq : q.check = true) {A : Set Table} (ha : MeasurableSet A) :
    Integrable (q.incidenceAt k) tableLaw ∧
    (∫ x in A, q.incidenceAt k x ∂tableLaw) =
      q.joined k (slices A true true) (slices univ) +
      q.joined k (slices univ true true) (slices A) := by
  obtain ⟨hu,hv,_⟩ := q.checks hq
  have hl (i) : Integrable
      (fun x => feature true true q.u i x * q.leftValue k i) tableLaw :=
    (column_integrable _ _ (Node.component_int hu i)).mul_const _
  have h₁ := integrable_finsetSum Finset.univ (fun i _ => hl i)
  have hr (i j : Slot) : Integrable
      (fun x => cell k q.a q.b q.c i j * feature q.straight q.positive q.v j x) tableLaw :=
    (column_integrable _ _ (Node.component_int hv j)).const_mul _
  have h₂ (i) := (integrable_finsetSum Finset.univ (fun j _ => hr i j)).const_mul
    (slices univ true true q.u i)
  have h₃ := integrable_finsetSum Finset.univ (fun i _ => h₂ i)
  refine ⟨h₁.add h₃,?_⟩
  unfold incidenceAt
  rw [integral_add h₁.integrableOn h₃.integrableOn,
    integral_finsetSum _ (fun i _ => (hl i).integrableOn),
    integral_finsetSum _ (fun i _ => (h₂ i).integrableOn)]
  unfold joined
  congr 1
  · simp only [integral_mul_const,feature_integral ha _ _ hu,leftValue]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul,integral_finsetSum _ (fun j _ => (hr i j).integrableOn)]
    simp only [integral_const_mul,feature_integral ha _ _ hv]

end Patch

def listIncidence (k : Bool) : List Patch → Table → ℝ
  | [],_ => 0
  | q::ps,x => q.incidenceAt k x + listIncidence k ps x

theorem list_sum {ps : List Patch} (hp : ps.all Patch.check = true) (k : Bool)
    {A : Set Table} (ha : MeasurableSet A) :
    Integrable (listIncidence k ps) tableLaw ∧
    (∫ x in A, listIncidence k ps x ∂tableLaw) =
      jointSum k (slices A true true) (slices univ) ps +
      jointSum k (slices univ true true) (slices A) ps := by
  induction ps with
  | nil => simp [listIncidence,jointSum]
  | cons q ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    obtain ⟨i,e⟩ := ih hp.2
    obtain ⟨j,f⟩ := q.incidence_sum k hp.1 ha
    refine ⟨j.add i,?_⟩
    simp only [listIncidence,jointSum]
    rw [integral_add j.integrableOn i.integrableOn,e,f]
    ring

def incidence (r : ℝ) (ps : List Patch) (x : Table) :=
  blend r (listIncidence true lowPairs x) (listIncidence false ps x)

theorem incidence_int {ps : List Patch} (hp : ps.all Patch.check = true) (r : ℝ)
    {A : Set Table} (ha : MeasurableSet A) :
    Integrable (incidence r ps) tableLaw ∧
    (∫ x in A, incidence r ps x ∂tableLaw) = jointIncidence r ps A := by
  obtain ⟨i,e⟩ := list_sum ((Bool.and_eq_true _ _).mp low_check).1 true ha
  obtain ⟨j,f⟩ := list_sum hp false ha
  refine ⟨(i.const_mul (1-r)).add (j.const_mul r),?_⟩
  unfold incidence jointIncidence jointCross blend
  rw [integral_add (i.const_mul _).integrableOn (j.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,e,f]
  ring

end Offers
end
end N18.Interpolation.LabelLaw.Ball
