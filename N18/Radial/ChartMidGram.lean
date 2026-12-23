import N18.Radial.ChartMidMean

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


def key (j : Fin 22) := ((catalogue j).straight,(catalogue j).positive)

def pair (j k : Fin 22) (a b : Fin 4) : ℚ :=
  if key j = key k then overlap j k * ortho a b else 0

def moment : Rect 88 88 := fun i m =>
  pair (index88.symm i).1 (index88.symm m).1 (index88.symm i).2 (index88.symm m).2

theorem vector_pair (j k : Fin 22) (a b : Fin 4) :
    let f := fun x => vector x (index88 (j,a)) * vector x (index88 (k,b))
    Integrable f tableLaw ∧ (∫ x, f x ∂tableLaw) = (pair j k a b:ℝ) := by
  let g := fun R => signal j a R * signal k b R
  let f := fun x => vector x (index88 (j,a)) * vector x (index88 (k,b))
  have e : f = if key j = key k then columnValue (key j).1 (key j).2 g else 0 := by
    funext x
    have h : f x = (if (x.1.2,x.2) = key j then signal j a x.1.1 else 0) *
        (if (x.1.2,x.2) = key k then signal k b x.1.1 else 0) := by
      simp only [f,vector,Equiv.symm_apply_apply,columnValue,key]
      rfl
    rw [h]
    by_cases t : (x.1.2,x.2) = key j
    · split_ifs <;> simp_all [columnValue,g]
    · split_ifs <;> simp_all [columnValue,g]
  change Integrable f tableLaw ∧ (∫ x, f x ∂tableLaw) = _
  rw [e,pair]
  split
  · have hi : Integrable g uniform := signal_product_int j k a b
    refine ⟨column_integrable _ _ hi,?_⟩
    have hx := column_integral (key j).1 (key j).2 hi MeasurableSet.univ
    rw [Set.preimage_univ,Measure.restrict_univ,Measure.restrict_univ] at hx
    rw [hx,Rat.cast_mul]
    exact signal_product j k a b
  · simp

theorem second : Second tableLaw vector moment := by
  constructor <;> intro i m <;>
    obtain ⟨⟨j,a⟩,rfl⟩ := index88.surjective i <;>
    obtain ⟨⟨k,b⟩,rfl⟩ := index88.surjective m
  · exact (vector_pair j k a b).1
  · simp only [moment,Equiv.symm_apply_apply]
    exact (vector_pair j k a b).2

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
