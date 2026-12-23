import N18.Radial.ChartTinyRebate

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole Real


def auxiliary (j : Fin 3) (R : Frame) := roof (Hats.height R)*shield j (longitude R)

theorem auxiliary_int (j : Fin 3) : Integrable (auxiliary j) uniform := by
  have hm := (Hats.hat_cont 0 (51/1000) (969/12400)).measurable.comp Hats.height_cont.measurable
  have hg := (shield_cont j).measurable.comp longitude_meas
  refine (integrable_const (1:ℝ)).mono' (hm.mul hg).aestronglyMeasurable ?_
  refine ae_of_all _ fun R => ?_
  rw [auxiliary,roof,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (Hats.hat_range roof_knots _).1 (shield_nn _ _))]
  exact mul_le_one₀ (Hats.hat_range roof_knots _).2 (shield_nn _ _) (shield_top _ _)

theorem auxiliary_mean (j : Fin 3) :
    (∫ R, auxiliary j R ∂uniform) = (969/12400/2)*width j := by
  have hf : Measurable roof := (Hats.hat_cont _ _ _).measurable
  have hg : Measurable (fun y => shield j (π*y)) := (shield_cont j).measurable.comp (by fun_prop)
  have hm : Measurable (fun p : ℝ × ℝ => roof p.1 * shield j (π*p.2)) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have h1 : (∫ z, roof z ∂unitLaw) = 969/12400/2 := by
    rw [unitLaw,← absolute_law]
    change (∫ z, roof z ∂Measure.map Hats.height uniform) = _
    rw [integral_map Hats.height_cont.measurable.aemeasurable
      hf.aestronglyMeasurable]
    exact (Hats.hat_mean roof_knots).trans (by rw [sub_zero])
  rw [← h1,← shield_unit,← integral_prod_mul,← (rect_law polar).map_eq,
    integral_map (rect_meas polar).aemeasurable hm.aestronglyMeasurable]
  simp only [auxiliary,polar_eq,mul_div_cancel₀ _ pi_pos.ne']

def quota (x : Table) := bill mark (fun i => sizeFee true i.1) x

theorem allowance_major (i : Slot) :
    Major {x | Interior x.1.1} (fun x => Cap.mid (1,i) x-price*quota x)
      ((969/12400/2) * width i.2) := by
  let G := auxiliary i.2
  have gg (R : Frame) : 0 ≤ G R :=
    mul_nonneg (Hats.hat_range roof_knots _).1 (shield_nn _ _)
  refine ⟨columnValue true true G,column_integrable _ _ (auxiliary_int _),?_,?_,?_⟩
  · intro x
    unfold columnValue
    split
    · exact gg _
    exact le_rfl
  · rintro ⟨⟨R,s⟩,b⟩ hx
    change Cap.mid (1,i) ((R,s),b) - price * quota ((R,s),b) ≤ _
    rw [quota,bill_size]
    cases s <;> cases b
    · simp [columnValue,Cap.mid,Cap.swap,mark,feature,catalogue]
    · simp [columnValue,Cap.mid,Cap.swap,mark,feature,catalogue]
    · simp [columnValue,Cap.mid,Cap.swap,mark,feature,catalogue]
    change Cap.mid (1,i) (northTag R) - price*NorthSize.weight R ≤ G R
    linarith only [show Cap.mid (1,i) (northTag R) ≤ price*NorthSize.weight R + G R from
      first_ok hx i]
  rw [← setIntegral_univ,column_integral _ _ (auxiliary_int _) MeasurableSet.univ,
    preimage_univ,setIntegral_univ]
  exact (auxiliary_mean _).le

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
