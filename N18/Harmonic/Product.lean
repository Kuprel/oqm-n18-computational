import N18.Harmonic.Lifted
/-!
# Integrating the pair law

Use the product of two copies of three-dimensional volume. The
radial weights are already included in the density.
-/
noncomputable section
namespace N18.Harmonic
open Radial MeasureTheory

abbrev JointDensity := E × E → ℝ

def rectangle (S T : Set E) (f : JointDensity) :=
  (∫ z, (S ×ˢ T).indicator f z)/denom^2

def Az.product (A : Az) (m : Bool) (B : Matrix) (z : E × E) :=
  joint B (A.vec m z.1) (A.vec m z.2)

theorem Az.product_int (A : Az) (m : Bool) (B : Matrix) : Integrable (A.product m B) := by
  exact integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun k _ =>
    ((A.int_F m i).const_mul (B i k)).mul_prod (A.int_F m k)

theorem shell_meas (k : K) : Measurable (fun x => shell x k) :=
  meas_length.mul ((tent_continuous k).measurable.comp meas_Z)

theorem Az.meas_one (A : Az) (m : Bool) : Measurable (fun z : E × E => A.modeOne m z.1 z.2) := by
  have h := A.meas_cs
  have h' := A.ortho.meas_cs
  unfold modeOne phaseOne sn
  fun_prop

theorem Az.meas_two (A : Az) (m : Bool) : Measurable (fun z : E × E => A.modeTwo m z.1 z.2) := by
  have h := A.meas_cs
  have h' := A.ortho.meas_cs
  unfold modeTwo phaseTwo wave cross sn
  split <;> fun_prop

theorem Law.kernel_meas (l : Law) (m j : Bool) : Measurable (l.kernel m j) := by
  unfold kernel surface
  refine Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun t _ => ?_
  refine Measurable.mul (((shell_meas k).comp measurable_fst).mul
    ((shell_meas t).comp measurable_snd)) ?_
  have h := east.meas_one m
  have h' := east.meas_two m
  unfold value
  fun_prop

theorem Law.kernel_int (l : Law) (m j : Bool) : Integrable (l.kernel m j) := by
  refine ((east.product_int m (l.full j)).const_mul 2).mono'
    (l.kernel_meas m j).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  rintro ⟨x,y⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (l.kernel_nn ..)]
  refine le_trans (le_add_of_nonneg_right (l.kernel_nn m j (x,east.meridian y))) ?_
  exact (l.fold_eq m j east x y).le

variable {S T : Set E} {f g : JointDensity}

theorem rectangle_nn (S T : Set E) (hf : ∀ z, 0 ≤ f z) : 0 ≤ rectangle S T f :=
  div_nonneg (integral_nonneg fun _ => Set.indicator_nonneg (fun z _ => hf z) _) (sq_nonneg _)

theorem rectangle_add (hs : MeasurableSet S) (ht : MeasurableSet T) (hf : Integrable f)
    (hg : Integrable g) :
    rectangle S T (fun z => f z+g z) = rectangle S T f + rectangle S T g := by
  unfold rectangle
  rw [← add_div,← integral_add (hf.indicator (hs.prod ht)) (hg.indicator (hs.prod ht))]
  congr 2
  ext z
  by_cases h : z ∈ S ×ˢ T <;> simp only [Set.indicator_of_mem,Set.indicator_of_notMem,h,
    not_false_eq_true,zero_add]

theorem rectangle_mul (S T : Set E) (c : ℝ) (f : JointDensity) :
    rectangle S T (fun z => c*f z) = c*rectangle S T f := by
  have e : (S ×ˢ T).indicator (fun z => c*f z) = fun z => c*(S ×ˢ T).indicator f z := by
    ext z
    by_cases h : z ∈ S ×ˢ T <;> simp [h]
  rw [rectangle,rectangle,e,integral_const_mul,mul_div_assoc]

theorem rectangle_product (hs : MeasurableSet S) (ht : MeasurableSet T)
    (A : Az) (m : Bool) (B : Matrix) :
    rectangle S T (A.product m B) = joint B (A.take m S) (A.take m T) := by
  have hi (i k : Ix) :
      IntegrableOn (fun z : E × E => B i k * A.vec m z.1 i * A.vec m z.2 k) (S ×ˢ T) :=
    (((A.int_F m i).const_mul (B i k)).mul_prod (A.int_F m k)).integrableOn
  rw [rectangle,integral_indicator (hs.prod ht)]
  unfold Az.product joint
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ => hi i k),
    Finset.sum_div]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [integral_finsetSum _ (fun k _ => hi i k),Finset.sum_div]
  refine Fintype.sum_congr _ _ fun k => ?_
  erw [setIntegral_prod_mul (μ:=volume) (ν:=volume) (fun x => B i k * A.vec m x i) (fun y => A.vec m y k) S T]
  rw [integral_const_mul,Az.take,Az.take,portion,portion,avg,avg,integral_indicator hs,
    integral_indicator ht]
  ring

#print axioms Law.kernel_int
#print axioms rectangle_product
end N18.Harmonic
