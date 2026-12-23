import N18.Radial.ThresholdBound

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Threshold
open N18.Interpolation.LabelLaw.Ball.Offers

def InField (f : Frame → ℝ) := ∃ v : Vector9, ∀ R, f R = field v R

namespace InField
variable {f g : Frame → ℝ}

theorem zero : InField (fun _ => 0) := by
  refine ⟨0,fun R => ?_⟩
  simp [field]

theorem add (hf : InField f) (hg : InField g) : InField (fun R => f R + g R) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,fun R => ?_⟩
  simp only [ha,hb,field,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem times (hf : InField f) (c : ℝ) : InField (fun R => f R * c) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨fun i j => a i j * c,fun R => ?_⟩
  simp only [ha,field,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem scale (hf : InField f) (c : ℝ) : InField (fun R => c * f R) := by
  simpa only [mul_comm c] using hf.times c

theorem sum {ι : Type} (s : Finset ι) {g : ι → Frame → ℝ} (h : ∀ i, InField (g i)) :
    InField (fun R => ∑ i ∈ s, g i R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem one (n : Fin 9) (i : Fin 7) : InField ((nodes n).feature i) := by
  refine ⟨fun j k => if (j,k) = (n,i) then 1 else 0,fun R => ?_⟩
  simp only [field,Prod.mk.eta,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  rfl

theorem knot {q : Node} (h : ∃ n, nodes n = q) (i : Fin 7) : InField (q.feature i) := by
  obtain ⟨n,rfl⟩ := h
  exact one n i

theorem column {q : Patch} (k : Bool) (M : Moments) (h : ∃ n, nodes n = q.v) :
    InField (q.value k M) := by
  unfold Patch.value Patch.factor
  apply sum
  intro i
  exact ((knot h i).scale _).scale _

theorem row {q : Patch} (k : Bool) (E : Set Frame) (hq : q.check = true)
    (h : ∃ n, nodes n = q.u) :
    InField (fun R => ∫ S in E, q.density k (R,S) ∂uniform) := by
  have hi (i) : Integrable (q.factor k i) uniform :=
    (q.v.feature_int (q.checks hq).2.1 i).const_mul _
  have he (R : Frame) : (∫ S in E, q.density k (R,S) ∂uniform) =
      ∑ i, q.u.feature i R * ∫ S in E, q.factor k i S ∂uniform := by
    simp_rw [Patch.factors]
    rw [integral_finsetSum _ fun i _ => ((hi i).const_mul (q.u.feature i R)).integrableOn]
    simp only [integral_const_mul]
  simp_rw [he]
  exact sum _ fun i => (knot h i).times _

end InField
end Threshold

end
end N18.Interpolation.LabelLaw.Ball
