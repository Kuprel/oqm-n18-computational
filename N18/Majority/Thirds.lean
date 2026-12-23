import N18.Majority.Hemispheres
import N18.Majority.SphericalHeight

/-! # Uniform height in the three slots, first for linear splines -/
noncomputable section
namespace N18.Majority
open Spherical (hinge_mean)

def threeSlots (f : ℝ → ℝ) :=
  height fun x => 1/3 * (f (zLow x) + f (zLow x) + f (zHigh x))

def BalancedHeight (f : ℝ → ℝ) : Prop := threeSlots f = height f

theorem threeSlots_eq (f : ℝ → ℝ) :
    threeSlots f = 1/3 * (height (fun x => f (zLow x)) +
        height (fun x => f (zLow x)) + height (fun x => f (zHigh x))) := by
  simp only [threeSlots,height.mul,height.add]

theorem BalancedHeight.fixed (c : ℝ) : BalancedHeight (fun _ => c) := by
  simp only [BalancedHeight,threeSlots,height.fixed]
  ring

theorem BalancedHeight.add {f g : ℝ → ℝ} (h : BalancedHeight f) (k : BalancedHeight g) :
    BalancedHeight (fun x => f x + g x) := by
  simp only [BalancedHeight,threeSlots_eq,height.add] at *
  linarith only [h,k]

theorem BalancedHeight.mul (c : ℝ) {f : ℝ → ℝ} (h : BalancedHeight f) :
    BalancedHeight (fun x => c*f x) := by
  simp only [BalancedHeight,threeSlots_eq,height.mul] at *
  linear_combination c*h

theorem BalancedHeight.hinge {b : ℝ} (hb : 0 ≤ b) (hk : b ≤ 1) :
    BalancedHeight (fun x => max (x-b) 0) := by
  rw [BalancedHeight,threeSlots_eq,hinge_mean hb hk]
  rcases le_total b (2/3) with h|h
  · have l : height (fun x => max (zLow x-b) 0) = 2/3*((1-3*b/2)^2/2) := by
      rw [← hinge_mean (by linarith : 0 ≤ 3*b/2) (by linarith),← height.mul]
      refine height.congr fun x => ?_
      rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2/3),mul_zero]
      congr 1
      unfold zLow
      ring
    have r : height (fun x => max (zHigh x-b) 0) = (2+1/2)/3-b := by
      have e := height_congr (f:=fun x => max (zHigh x-b) 0) (g:=fun x => (2+x)/3-b)
        fun x hx _ => max_eq_left (by unfold zHigh;linarith)
      rw [e,height.sub,height.div,height.add,height_one,height.fixed,height.fixed]
    rw [l,r]
    ring
  · have l : height (fun x => max (zLow x-b) 0) = 0 := by
      refine Eq.trans ?_ (height.fixed 0)
      refine height_congr fun x _ hx => ?_
      exact max_eq_right (by unfold zLow;linarith)
    have r : height (fun x => max (zHigh x-b) 0) = 1/3*((1-(3*b-2))^2/2) := by
      rw [← hinge_mean (by linarith : 0 ≤ 3*b-2) (by linarith),← height.mul]
      refine height.congr fun x => ?_
      rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/3),mul_zero]
      congr 1
      unfold zHigh
      ring
    rw [l,r]
    ring

#print axioms BalancedHeight.hinge
end N18.Majority
