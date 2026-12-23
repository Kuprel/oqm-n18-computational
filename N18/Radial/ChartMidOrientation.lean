import N18.Radial.ChartMidSelected

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


theorem cut_incidence (r : ℝ) {ps : List Patch} (hp : ps.all matchPair = true)
    {A : Set Table} (ha : MeasurableSet A) :
    cross (kernel r ps) (cut A) (cut Set.univ) = jointIncidence r ps A := by
  rw [cut,cut,integrate ha,integrate MeasurableSet.univ,energy r hp]
  rfl

theorem oriented (dual : Bool) {A : Set Table} (ha : MeasurableSet A)
    {r : ℝ} {ps : List Patch} (hp : ps.all matchPair = true) (hc : ps.all Patch.check = true)
    (ht : coupled r ps (slices Set.univ) = 1) {D : Field}
    (hd : Integrable (realize D) tableLaw) (hm : (∫ x, realize D x ∂tableLaw) = 1) :
    deficit ps r D A =
      cross (kernel r ps) (cut (selected dual A)) (cut (selected dual A))/2 -
        Moment.Split.charge (kernel r ps) dual (cut (selected dual A)) (cut Set.univ)
          (∫ x in selected dual A, realize D x ∂tableLaw) := by
  rw [deficit,cut_energy r hp (selected_meas dual ha)]
  cases dual
  · simp only [selected,Moment.Split.charge,Bool.false_eq_true,if_false]
    linarith only [integral_add_compl ha hd,hm]
  · simp only [selected,Moment.Split.charge,if_true,cut_incidence r hp ha.compl]
    linarith only [compl_identity ha hc r,ht]

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
