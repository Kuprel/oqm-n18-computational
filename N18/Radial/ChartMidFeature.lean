import N18.Radial.ChartMidEnergy

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real

def frequency : Fin 4 → ℕ := ![0,1,2,4]

def tone (h : Fin 4) (φ : ℝ) := cos (frequency h * φ)

theorem tone_formula (h : Fin 4) (φ : ℝ) :
    tone h φ = ∑ s : Slot, Mesh.factor s φ * projection s h := by
  have f : cos (4*φ) = 2*(2*cos φ^2-1)^2-1 := by
    rw [show 4*φ=2*(2*φ) by ring,cos_two_mul,cos_two_mul]
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  fin_cases h <;> norm_num [Fin.sum_univ_succ,Mesh.factor,projection,tone,frequency,level,
    fourth,f,cos_two_mul] <;> ring

def signal (j : Fin 22) (h : Fin 4) (R : Frame) :=
  (catalogue j).node.weight (zed R)*tone h (Mesh.longitude R)

def vector (x : Table) : V 88 :=
  fun i =>
    let j := (index88.symm i).1
    columnValue (catalogue j).straight (catalogue j).positive
      (signal j (index88.symm i).2) x

theorem signal_int (j : Fin 22) (h : Fin 4) : Integrable (signal j h) uniform :=
  int_weight (catalogue j).node.integrable
    (continuous_cos.measurable.comp (measurable_const.mul Mesh.longitude_meas))
    (fun _ => abs_cos_le_one _)

theorem vector_finite : Moment.Finite tableLaw vector :=
  fun _ => column_integrable _ _ (signal_int _ _)

theorem vector_eq (j : Fin 22) (h : Fin 4) (x : Table) :
    vector x (index88 (j,h)) =
      Bank.hat j x.1.2 x.2 (Hats.height x.1.1) * tone h (Mesh.longitude x.1.1) := by
  simp only [vector,Equiv.symm_apply_apply,signal,columnValue,Bank.hat,Key.node,
    Node.weight,Hats.height]
  split <;> simp

theorem integrate {A : Set Table} (ha : MeasurableSet A) :
    vecInt tableLaw vector A = compressed (slices A) := by
  funext i
  obtain ⟨⟨j,h⟩,rfl⟩ := index88.surjective i
  simp only [vecInt,vector,compressed,Equiv.symm_apply_apply]
  rw [column_integral _ _ (signal_int j h) ha]
  let E := tag (catalogue j).straight (catalogue j).positive ⁻¹' A
  have e : signal j h =ᵐ[uniform.restrict E]
      fun R => ∑ s : Slot, (catalogue j).node.component s R * projection s h := by
    filter_upwards [ae_restrict_of_ae (s:=E) Mesh.longitude_factor] with R hR
    simp only [signal,tone_formula,mul_sum,Node.component,hR,mul_assoc]
  rw [integral_congr_ae e,integral_finsetSum _ (fun s _ =>
    ((Node.component_int (node_valid j) s).mul_const (projection s h)).integrableOn)]
  simp only [integral_mul_const]
  rfl

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
