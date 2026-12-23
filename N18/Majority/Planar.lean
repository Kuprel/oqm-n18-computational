import N18.Majority.Moments

/-! # Which test vectors require only the first two cosine moments -/
noncomputable section
namespace N18.Majority
open Wheel Mean Real
open Harmonic (phi sg H sum_four)

/-- Vanishing mixed coefficient in every group of four corners. -/
def Planar (v : Vec) := ∀ k : Pos,
  v (k,false,false)+v (k,true,true) = v (k,true,false)+v (k,false,true)

theorem mark_planar (w : Quote) : Planar (mark w) := by
  intro k
  simp only [mark,Coeff.corner,Bool.false_eq_true,↓reduceIte]
  push_cast
  ring

theorem row_planar (v : Model) (s : Bool) (i : Place) : Planar (v.full s i) := by
  intro k
  rcases i with ⟨i,(_|_),(_|_)⟩ <;> cases s <;>
    simp only [Model.full,augmented,coeff,Model.mat,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
      rho,reserveN] <;> push_cast <;> ring

theorem col_planar (v : Model) (s : Bool) (j : Place) :
    Planar (fun i => v.full s i j) := by
  intro k
  rcases j with ⟨j,(_|_),(_|_)⟩ <;> cases s <;>
    simp only [Model.full,augmented,coeff,Model.mat,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
      rho,reserveN] <;> push_cast <;> ring

theorem Planar.affine {v : Vec} (h : Planar v) (k : Pos) :
    ∃ a b c : ℝ, ∀ x y, fiber v k x y = a + b*x + c*y := by
  refine ⟨(v (k,true,false)+v (k,false,true))/2,
    (v (k,false,false)-v (k,true,false))/2,(v (k,false,false)-v (k,false,true))/2,?_⟩
  intro x y
  have e : v (k,true,true) = v (k,true,false)+v (k,false,true)-v (k,false,false) := by
    linarith only [h k]
  rw [fiber,sum_four,e]
  simp only [phi,sg,Bool.false_eq_true,↓reduceIte]
  ring

def localValue (v : Vec) (p : Hat) (x y : ℝ) := p.atPoint fun k => fiber v k x y
def angular (v : Vec) (p : Hat) (θ : ℝ) :=
  localValue v p (Fence.ax (cos θ)) (Fence.ay (cos θ))

theorem Planar.local_form {v : Vec} (h : Planar v) (p : Hat) :
    ∃ a b c : ℝ, ∀ x y, localValue v p x y = a + b*x + c*y := by
  obtain ⟨a,b,c,h₁⟩ := h.affine p.j.castSucc
  obtain ⟨d,e,f,h₂⟩ := h.affine p.j.succ
  refine ⟨a*p.u+d*p.v,b*p.u+e*p.v,c*p.u+f*p.v,fun x y => ?_⟩
  rw [localValue,Hat.atPoint,h₁,h₂]
  ring

theorem angular_periodic (v : Vec) (p : Hat) : Function.Periodic (angular v p) (2*π) := by
  intro θ
  simp only [angular,cos_add_two_pi]

theorem cos_limited : Limited cos := ⟨1,abs_cos_le_one⟩

theorem Planar.limited {v : Vec} (h : Planar v) (p : Hat) : Limited (angular v p) := by
  obtain ⟨a,b,c,d⟩ := h.local_form p
  unfold angular
  simp only [d,Fence.ax,Fence.ay,← cos_two_mul,div_eq_mul_inv]
  exact ((Limited.const a).add ((Limited.const b).mul (cos_limited.mul (Limited.const _)))).add
    ((Limited.const c).mul ((cos_limited.pre (fun t => 2*t)).mul (Limited.const _)))

variable {m : ℕ} [NeZero m]
theorem Planar.on_grid {v : Vec} (h : Planar v) (hm : 500 ≤ m) (p : Hat)
    (u : CircleIx m × Offset m) :
    roundAt hm u.2 (fun j => localValue v p (Wheel.first (rounded u j)) (Wheel.second (rounded u j))) =
      angular v p (actual u) := by
  obtain ⟨a,b,c,d⟩ := h.local_form p
  simp only [angular,d,Mean.add,Mean.fixed,Mean.mul,E_first,E_second]

theorem Planar.circle {v : Vec} (h : Planar v) (hm : 500 ≤ m) (p : Hat)
    {f : ℝ → ℝ} (hp : Function.Periodic f (2*π)) (hb : Limited f) :
    onCircle hm f (fun i => localValue v p (Wheel.first i) (Wheel.second i)) =
    longitude fun θ => angular v p θ * f θ := by
  rw [circle_eq hm hp]
  simp only [h.on_grid]
  exact orbit_actual (fun θ => congrArg₂ (·*·) (angular_periodic v p θ) (hp θ)) ((h.limited p).mul hb)

#print axioms Planar.circle
#print axioms col_planar
end N18.Majority
