import N18.Majority.Places

/-! # The law of a selected label and an Alice outcome in the standard frame -/
noncomputable section
namespace N18.Majority
open Wheel

variable {m n : ℕ} {a : Design m n} {c s t u x : ℝ}
    {o : Corridor a c s} (w : Observation o t u) (b : Slice a x)

def northernLaw (c s t u : ℝ) (α : Bool) : Functional Token where
  toFun f := height fun z => longitude fun θ => northDose c s t u α z θ * f (.north,z,θ)
  map_add' f g := by simp only [Pi.add_apply,mul_add,longitude.add,height.add]
  map_smul' k f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm _ k,longitude.mul,height.mul]

theorem northernLaw_eq (c s t u : ℝ) (α : Bool) (f : Token → ℝ) :
    northernLaw c s t u α f =
      height fun z => longitude fun θ => northDose c s t u α z θ * f (.north,z,θ) := rfl

def Weights.evaluate (r : Weights) (x χ θ : ℝ) : Functional Token where
  toFun f := r.dot (places f x χ θ)
  map_add' f g := by simp only [dot,places,Pi.add_apply];ring
  map_smul' k f := by
    simp only [dot,places,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem Weights.evaluate_eq (r : Weights) (x χ θ : ℝ) (f : Token → ℝ) :
    r.evaluate x χ θ f = r.dot (places f x χ θ) := rfl

theorem Design.bySlice_mul (a : Design m n) (k : ℝ) (g : (x : ℝ) → Slice a x → ℝ) :
    height (a.bySlice fun x b => k*g x b) = k*height (a.bySlice g) := by
  rw [← height.mul]
  exact height_congr fun _ h j => by simp only [a.bySlice_eq _ ⟨h,j⟩]

variable [NeZero n]

def Slice.chunk (α : Bool) : Functional Token where
  toFun f := 1/3 * orbit n fun q => (b.outcomes w q α).evaluate x b.angle (actual q) f
  map_add' f g := by simp only [map_add,(orbit n).add,mul_add]
  map_smul' k f := by
    simp only [map_smul,RingHom.id_apply,smul_eq_mul,(orbit n).mul,mul_left_comm _ k]

def Observation.southern (α : Bool) : Functional Token where
  toFun f := height (a.bySlice fun _ b => b.chunk w α f)
  map_add' f g := by simp only [map_add,a.bySlice_add]
  map_smul' k f := by simp only [map_smul,RingHom.id_apply,smul_eq_mul,a.bySlice_mul]

theorem Slice.chunk_eq (α : Bool) (f : Token → ℝ) :
    b.chunk w α f = 1/3 * orbit n fun q =>
      (b.outcomes w q α).dot (places f x b.angle (actual q)) := rfl

theorem Observation.southern_eq (α : Bool) (f : Token → ℝ) :
    w.southern α f = height (a.bySlice fun _ b => b.chunk w α f) := rfl

namespace Observation
def target (α : Bool) := northernLaw c s t u α + w.southern α
def marginalLaw := w.target true + w.target false

theorem target_eq (α : Bool) (f : Token → ℝ) :
    w.target α f = northernLaw c s t u α f + w.southern α f := rfl

theorem marginal_eq (f : Token → ℝ) :
    w.marginalLaw f = w.target true f + w.target false f := rfl

theorem north_total {c : ℝ} (hc : 0 ≤ c) (s t u : ℝ) (f : Token → ℝ) :
    northernLaw c s t u true f + northernLaw c s t u false f =
    northMass c s t u (onFace f .north) := by
  rw [northernLaw_eq,northernLaw_eq,← height.add]
  refine height_congr fun x hx _ => ?_
  rw [← longitude.add]
  exact longitude.congr fun θ => by simp only [← add_mul,north_sum (mul_nonneg hc hx),onFace]

theorem south_total {f : Token → ℝ} (e : EvenLabel f) :
    w.southern true f + w.southern false f = w.southMass (facesOf f) := by
  rw [southern_eq,southern_eq,← a.bySlice_add]
  refine height_congr fun x hx hk => ?_
  simp only [southPart,a.bySlice_eq _ ⟨hx,hk⟩,Slice.part,Slice.marginal,Slice.amount,
    Slice.chunk_eq,e.tests,(orbit n).add,mul_add]

theorem marginal_faces {f : Token → ℝ} (e : EvenLabel f) :
    w.marginalLaw f = w.selected (facesOf f) := by
  rw [marginal_eq,target_eq,target_eq,add_add_add_comm,
    north_total (c_bounds o.left.accurate o.right.accurate o.mix).1.1,w.south_total e]
  rfl

#print axioms marginal_faces
end Observation
end N18.Majority
