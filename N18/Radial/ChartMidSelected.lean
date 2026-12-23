import N18.Radial.ChartMidNorth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


theorem size_dot {A : Set Table} (ha : MeasurableSet A) :
    Shells.inner qVec (cut A) = NorthSize.q (northTag ⁻¹' A) := by
  rw [inner_comm,cut,vector_finite.eval,← size_integral ha]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [Mesh.almost] with x hx
  rw [Shells.inner,expand88]
  have e (j : Fin 22) : (∑ h : Fin 4, vector x (index88 (j,h)) * qVec (index88 (j,h))) =
      (north j:ℝ) * Bank.hat j x.1.2 x.2 (Hats.height x.1.1) := by
    simp [qVec,vector_eq,tone,frequency,mul_ite,mul_comm]
  simp only [e]
  rw [north_sum _ _ ⟨hx.height.1,hx.height.2.le⟩,sizeWeight,columnValue,
    NorthSize.weight_formula]

def selected (dual : Bool) (A : Set Table) := if dual then Aᶜ else A

def size (dual : Bool) (q : ℝ) := if dual then 1-q else q

theorem selected_meas (dual : Bool) {A : Set Table} (ha : MeasurableSet A) :
    MeasurableSet (selected dual A) := by
  cases dual
  · exact ha
  · exact ha.compl

theorem selected_size (dual : Bool) {A : Set Table} (ha : MeasurableSet A) :
    Shells.inner qVec (cut (selected dual A)) = size dual (NorthSize.q (northTag ⁻¹' A)) := by
  rw [size_dot (selected_meas dual ha)]
  cases dual
  · rfl
  · simp only [selected,size,if_true,preimage_compl]
    exact complement_size ((tag_meas true true) ha)

theorem cut_energy (r : ℝ) {ps : List Patch} (hp : ps.all matchPair = true)
    {A : Set Table} (ha : MeasurableSet A) :
    cross (kernel r ps) (cut A) (cut A)/2 = coupled r ps (slices A) := by
  rw [cut,integrate ha,energy r hp]
  change (_+_)/2 = jointCross r ps (slices A) (slices A)
  ring

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
