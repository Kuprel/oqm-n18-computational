import N18.Radial.ChartMidFeature

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real

def cut (A : Set Table) := vecInt tableLaw vector A

theorem cut_point {A : Set Table} (ha : MeasurableSet A) (j : Fin 22) (h : Fin 4) :
    cut A (index88 (j,h)) = ∫ R in tag (catalogue j).straight (catalogue j).positive ⁻¹' A,
      signal j h R ∂uniform := by
  simp only [cut,vecInt,vector,Equiv.symm_apply_apply]
  exact column_integral _ _ (signal_int j h) ha

theorem cut_bound {A : Set Table} (ha : MeasurableSet A) (j : Fin 22) (h : Fin 4) :
    |cut A (index88 (j,h))| ≤ ((catalogue j).node.mass:ℝ) := by
  rw [cut_point ha,← (catalogue j).node.mean (node_valid j)]
  refine abs_integral_le_integral_abs.trans ?_
  refine le_trans (integral_mono (signal_int j h).abs.integrableOn
    (catalogue j).node.integrable.integrableOn ?_) ?_
  · intro R
    change |signal j h R| ≤ _
    rw [signal,abs_mul,abs_of_nonneg ((catalogue j).node.range (node_valid j) _).1]
    exact mul_le_of_le_one_right ((catalogue j).node.range (node_valid j) _).1
      (abs_cos_le_one _)
  · exact setIntegral_le_integral (catalogue j).node.integrable
      (ae_of_all _ fun R => ((catalogue j).node.range (node_valid j) _).1)

set_option maxRecDepth 8192 in
theorem total_mass : (∑ i, (catalogue i).node.mass) = 4 := by decide +kernel

theorem cut_l1 {A : Set Table} (ha : MeasurableSet A) : l1 (cut A) ≤ 16 := by
  rw [l1,expand88]
  refine (sum_le_sum fun j _ => sum_le_sum fun h _ => cut_bound ha j h).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,← Rat.cast_sum,
    total_mass]
  norm_num

theorem table_mass : tableLaw.real univ = 4 := by
  have e := four (integrable_const (μ:=tableLaw) (1:ℝ))
  norm_num at e
  exact e

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
