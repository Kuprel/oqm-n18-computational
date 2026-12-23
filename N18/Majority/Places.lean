import N18.Majority.FoldedLaw

/-!
# From a test on labels to a test on a marked triple

The side labels store the longitude of the opposite low point. The
longitude of the centre can be recovered from the height and the label.
-/
noncomputable section
namespace N18.Majority
open Wheel
open Harmonic (quoteAt sg)

def places (f : Token → ℝ) (x χ θ : ℝ) : Weights :=
  ⟨f (.partner .lower,x,θ-χ),f (.partner .lower,x,θ+χ),f (.partner .upper,x,θ),
   f (.partner .center,x,θ),f (.partner .side,x,θ+χ),f (.twin,x,θ-χ),f (.partner .top,x,θ)⟩

variable {f : Token → ℝ}

theorem places_ok (h : UnitRange f) (x χ θ : ℝ) : (places f x χ θ).InUnit :=
  ⟨⟨(h _).1,(h _).1,(h _).1,(h _).1,(h _).1,(h _).1,(h _).1⟩,
    (h _).2,(h _).2,(h _).2,(h _).2,(h _).2,(h _).2,(h _).2⟩

def facesOf (f : Token → ℝ) : Selection :=
  ⟨onFace f .north,fun k => onFace f (.partner k)⟩

theorem Regular.faces (h : Regular f) (e : EvenLabel f) : (facesOf f).Ok := by
  constructor
  · exact ⟨fun _ _ => h.range _,h.periodic _,fun _ x θ => e (.north,x,θ)⟩
  · intro k
    refine ⟨fun _ _ => h.range _,h.periodic _,fun r x θ => ?_⟩
    have u := e (.partner k,x,θ)
    rw [reflectLabel,Face.plain r] at u
    exact u

theorem EvenLabel.tests (h : EvenLabel f) (x χ θ : ℝ) :
    places f x χ θ = (facesOf f).tests x χ θ := by
  have t : f (.partner .side,x,-(θ-χ)) = f (.twin,x,θ-χ) := h (.twin,x,θ-χ)
  simp only [places,Selection.tests,facesOf,onFace,t]

def fullSelection := facesOf (fun _ => 1)

theorem full_ok : fullSelection.Ok := regular_one.faces (fun _ => rfl)

theorem Weights.full (p : Weights) (x χ θ : ℝ) :
    p.dot (fullSelection.tests x χ θ) = p.mass := by
  simp only [dot,fullSelection,facesOf,Selection.tests,onFace,mul_one,mass]

def northDose (c s t u : ℝ) (α : Bool) (z θ : ℝ) :=
  max (c*z + oriented (!α) (spin s t u z (radius z) θ)) 0

theorem north_sum {c z : ℝ} (h : 0 ≤ c*z) (s t u θ : ℝ) :
    northDose c s t u true z θ + northDose c s t u false z θ =
    latitude false c s t u z θ := by
  simp only [northDose,Bool.not_true,Bool.not_false,oriented,Bool.false_eq_true,↓reduceIte,
    latitude,quoteAt,sg,one_mul,abs_eq_max_neg]
  generalize spin s t u z (radius z) θ = p
  simp only [max_def]
  split_ifs <;> linarith

#print axioms north_sum
end N18.Majority
