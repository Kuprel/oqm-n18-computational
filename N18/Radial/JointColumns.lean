import N18.Radial.JointSample

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Offers
open Phase Finset

def columnValue (a b : Bool) (f : Frame → ℝ) (x : Table) :=
  if (x.1.2,x.2) = (a,b) then f x.1.1 else 0

theorem column_integrable (a b : Bool) {f : Frame → ℝ} (hf : Integrable f uniform) :
    Integrable (columnValue a b f) tableLaw := by
  rw [tableLaw,integrable_both,integrable_both,integrable_both]
  cases a <;> cases b <;> simp [columnValue,hf]

theorem column_integral (a b : Bool) {f : Frame → ℝ} (hf : Integrable f uniform)
    {A : Set Table} (ha : MeasurableSet A) :
    (∫ x in A, columnValue a b f x ∂tableLaw) = ∫ R in tag a b ⁻¹' A, f R ∂uniform := by
  let g := (tag a b ⁻¹' A).indicator f
  have hg : Integrable g uniform := hf.indicator ((tag_meas a b) ha)
  rw [← integral_indicator ha,← integral_indicator ((tag_meas a b) ha)]
  have h : A.indicator (columnValue a b f) = columnValue a b g := by
    funext x
    rcases x with ⟨⟨R,s⟩,t⟩
    by_cases h : (s,t) = (a,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [columnValue,g,indicator,tag]
      rfl
    · simp [columnValue,h,indicator]
  rw [h,four (column_integrable a b hg)]
  change _ = ∫ R, g R ∂uniform
  generalize g = g'
  cases a <;> cases b <;> simp [northTag,tag,columnValue]

def feature (s b : Bool) (q : Node) (i : Slot) :=
  columnValue s b (q.component i)

def sizeWeight := columnValue true true NorthSize.weight

theorem feature_integral {A : Set Table} (ha : MeasurableSet A)
    (s b : Bool) {q : Node} (hq : q.valid = true) (i : Slot) :
    (∫ x in A, feature s b q i x ∂tableLaw) = slices A s b q i :=
  column_integral s b (Node.component_int hq i) ha

theorem size_integral {A : Set Table} (ha : MeasurableSet A) :
    (∫ x in A, sizeWeight x ∂tableLaw) = NorthSize.q (northTag ⁻¹' A) :=
  column_integral true true NorthSize.weight_int ha

end Offers
end
end N18.Interpolation.LabelLaw.Ball
