import N18.Harmonic.Product
/-!
# Reflection on one or both factors
-/
noncomputable section
namespace N18.Harmonic
open Radial MeasureTheory

variable {S T : Set E}

theorem rectangle_iso (L R : E ≃ₗᵢ[ℝ] E) (S T : Set E) (f : JointDensity) :
    rectangle (L ⁻¹' S) (R ⁻¹' T) (fun z => f (L z.1,R z.2)) = rectangle S T f := by
  have he : MeasurableEmbedding (Prod.map (⇑L) (⇑R)) :=
    (L.toHomeomorph.prodCongr R.toHomeomorph).measurableEmbedding
  have e := (L.measurePreserving.prod R.measurePreserving).integral_comp he
    ((S ×ˢ T).indicator f)
  unfold rectangle
  refine congrArg (· /denom^2) (Eq.trans ?_ e)
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  rfl

def Az.image (A : Az) (S : Set E) := A.meridian ⁻¹' S

theorem Az.image_meas (A : Az) (hs : MeasurableSet S) : MeasurableSet (A.image S) :=
  A.meridian.continuous.measurable hs

theorem Az.image_twice (A : Az) (S : Set E) : A.image (A.image S) = S := by
  ext x
  simp only [image,Set.mem_preimage,A.meridian_twice]

theorem Az.image_union (A : Az) (S : Set E) : A.image (S ∪ A.image S) = S ∪ A.image S := by
  rw [show A.image (S ∪ A.image S) = A.image S ∪ A.image (A.image S) from rfl,
    A.image_twice,Set.union_comm]

theorem Az.image_inter (A : Az) (S : Set E) : A.image (S ∩ A.image S) = S ∩ A.image S := by
  rw [show A.image (S ∩ A.image S) = A.image S ∩ A.image (A.image S) from rfl,
    A.image_twice,Set.inter_comm]

theorem Axis.image_cost {u : Direction} (a : Axis u) (p : ℝ) (S T : Set E) :
    CutCost p u (a.A.image S) (a.A.image T) = CutCost p u S T := by
  have aux (j : Bool) (R : Set E) :
      portion (a.A.image R) (need p u j) = portion R (need p u j) := by
    unfold portion avg
    rw [← change_var a.A.meridian (R.indicator (need p u j))]
    simp only [Az.image,Set.indicator,a.meridian_need]
    rfl
  rw [CutCost,CutCost,aux,aux]

theorem Law.image_eq (l : Law) (m j : Bool) (A : Az) (S T : Set E) :
    rectangle (A.image S) (A.image T) (l.kernel m j) = rectangle S T (l.kernel m j) := by
  simpa only [Az.image,l.even] using rectangle_iso A.meridian A.meridian S T (l.kernel m j)

theorem Law.symmetric (l : Law) (m j : Bool) (A : Az)
    (hs : MeasurableSet S) (ht : MeasurableSet T) (h : A.image T = T) :
    rectangle S T (l.kernel m j) = joint (l.full j) (A.take m S) (A.take m T) := by
  let L := LinearIsometryEquiv.refl ℝ E
  let k : JointDensity := fun z => l.kernel m j (z.1,A.meridian z.2)
  have hi : Integrable k :=
    (L.measurePreserving.prod A.meridian.measurePreserving).integrable_comp_of_integrable
      (l.kernel_int m j)
  have e : rectangle S T k = rectangle S T (l.kernel m j) := by
    have q : rectangle S (A.image T) k = rectangle S T (l.kernel m j) :=
      rectangle_iso L A.meridian S T _
    rwa [h] at q
  have eq : (fun z => l.kernel m j z+k z) = (fun z => 2*A.product m (l.full j) z) := by
    funext z
    obtain ⟨x,y⟩ := z
    exact l.fold_eq m j A x y
  have t := rectangle_add hs ht (l.kernel_int m j) hi
  rw [e,eq,rectangle_mul,rectangle_product hs ht] at t
  linarith only [t]

#print axioms Law.symmetric
#print axioms Law.image_eq
end N18.Harmonic
