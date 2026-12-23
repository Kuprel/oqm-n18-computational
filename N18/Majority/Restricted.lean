import N18.Majority.Bridge
import N18.Majority.Segment

/-! # Exact pair mass, and the northern price, for a cut on the physical spaces -/
noncomputable section
namespace N18.Majority
open Harmonic (total total_sum total_mul_left total_eq)

def Equivalent (u v : Vec) := ∀ w, Planar w → pairing w u = pairing w v

theorem Equivalent.joint_eq {x x' y y' : Vec} (h : Equivalent x x') (k : Equivalent y y')
    (v : Model) (s : Bool) : joint (v.full s) x y = joint (v.full s) x' y' := by
  have e₁ : joint (v.full s) x y = joint (v.full s) x' y := by
    rw [joint,joint,Finset.sum_comm,Finset.sum_comm (f:=fun i j => v.full s i j * x' i * y j)]
    refine Fintype.sum_congr _ _ fun j => ?_
    rw [← Finset.sum_mul,← Finset.sum_mul]
    exact congrArg (· * y j) (h _ (col_planar v s j))
  rw [e₁,joint,joint]
  refine Fintype.sum_congr _ _ fun i => ?_
  simp only [mul_right_comm (v.full s i _) (x' i),← Finset.sum_mul]
  exact congrArg (· * x' i) (k _ (row_planar v s i))

def northRaster (g : Spec) := draw (windowsN g) northY North.h
def partnerRaster (g : Spec) (k : Family) :=
  draw (windowsF g) tripleY (fun p => k.hat p)

def realN (g : Spec) (u : Selection) := restrictTo (northRaster g) (complement u.north)
def realF (g : Spec) (u : Selection) : Vec := fun i =>
  total families fun k => k.weight * restrictTo (partnerRaster g k) (complement (u.partner k)) i

theorem pairing_total {α : Type} (xs : List α) (v : Vec) (c : α → ℝ) (f : α → Vec) :
    pairing v (fun i => total xs fun k => c k*f k i) =
    total xs fun k => c k*pairing v (f k) := by
  simp only [pairing,← total_mul_left]
  rw [total_sum]
  refine total_eq _ fun _ _ => ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun _ => mul_left_comm ..

namespace Design
variable {m n : ℕ} [NeZero m] [NeZero n] (a : Design m n) {u : Selection}

omit [NeZero n] in
theorem equivN (h : u.Ok) : Equivalent (a.inN u) (realN a.g u) := by
  rw [a.inside_momentN h]
  exact fun _ hw => hw.bridge h.north.complement a.hm _ _ North.h

omit [NeZero m] in
theorem equivF (h : u.Ok) : Equivalent (a.inF u) (realF a.g u) := by
  intro v hv
  have e := funext (a.inside_momentF h)
  unfold realF
  rw [e,pairing_total _ _ _ (fun k => a.momentF k (complement (u.partner k))),
    pairing_total _ _ _ (fun k => restrictTo (partnerRaster a.g k) (complement (u.partner k)))]
  refine total_eq _ fun k _ => congrArg (k.weight * ·) ?_
  exact hv.bridge (h.south k).complement a.hn _ _ (fun p => k.hat p)

theorem exact_pair (h : u.Ok) (v : Vertex) :
    a.confined v u = main v.law (realN a.g u) (realF a.g u) := by
  rw [confined,main,main,(a.equivN h).joint_eq (a.equivN h),(a.equivN h).joint_eq (a.equivF h)]

omit [NeZero n] in
theorem exact_price (h : u.Ok) (w : Quote) :
    pairing (mark w) (a.inN u) =
      height (fun x => longitude fun θ =>
        atHeight (windowsN a.g) northY x (fun p => evalMark w p (Real.cos θ)) *
          complement u.north x θ) := by
  rw [a.equivN h _ (mark_planar w),realN,restrict_pair]
  refine Mean.congr _ fun x => Mean.congr _ fun θ => congrArg (· * _) ?_
  unfold northRaster draw
  rw [vertical_pair (windowsN a.g) northY x (mark w) (fun p : North => exactRay p.h θ)]
  simp only [analytic_pair]
  rfl

#print axioms exact_price
#print axioms exact_pair
end Design
end N18.Majority
