import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Replacing pairs of binary tables by majority tables

Every identity here is pointwise in Bob's setting. The three transfers
can be different for the two Alice outcomes. Each transfer is made only
within a single outcome.
-/
namespace N18.Majority

def maj (a b c : Bool) : Bool := if b == c then b else a

def hit (b t : Bool) : ℝ := if b = t then 1 else 0

theorem maj_symm (a b c : Bool) : maj a b c = maj b c a := by
  cases a <;> cases b <;> cases c <;> rfl

theorem replace_pair (a b c t : Bool) :
    hit (maj a b c) t + hit (maj (!a) b c) t = hit b t + hit c t := by
  cases a <;> cases b <;> cases c <;> cases t <;> simp [maj,hit]

/-- Weights on the three original tables, the central majority and
the three one-flip majorities, in that order. -/
structure Weights where
  s₁ : ℝ
  s₂ : ℝ
  s₃ : ℝ
  center : ℝ
  b₁ : ℝ
  b₂ : ℝ
  b₃ : ℝ

def Weights.Nonneg (w : Weights) : Prop :=
  0 ≤ w.s₁ ∧ 0 ≤ w.s₂ ∧ 0 ≤ w.s₃ ∧ 0 ≤ w.center ∧
  0 ≤ w.b₁ ∧ 0 ≤ w.b₂ ∧ 0 ≤ w.b₃

def Weights.mass (w : Weights) :=
  w.s₁ + w.s₂ + w.s₃ + w.center + w.b₁ + w.b₂ + w.b₃

def Weights.response (w : Weights) (a b c t : Bool) :=
  w.s₁*hit a t + w.s₂*hit b t + w.s₃*hit c t +
  w.center*hit (maj a b c) t + w.b₁*hit (maj (!a) b c) t +
  w.b₂*hit (maj (!b) c a) t + w.b₃*hit (maj (!c) a b) t

def move (x y z i j k : ℝ) : Weights :=
  ⟨x-j-k, y-k-i, z-i-j, i+j+k, i, j, k⟩

theorem move_nonneg {x y z i j k : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hx : j+k ≤ x) (hy : k+i ≤ y) (hz : i+j ≤ z) :
    (move x y z i j k).Nonneg := by
  unfold move Weights.Nonneg
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, by linarith, hi, hj, hk⟩

theorem move_mass (x y z i j k : ℝ) : (move x y z i j k).mass = x+y+z := by
  simp only [move, Weights.mass]
  ring

theorem move_response (x y z i j k : ℝ) (a b c t : Bool) :
    (move x y z i j k).response a b c t = x*hit a t + y*hit b t + z*hit c t := by
  have h₁ := congrArg (i * ·) (replace_pair a b c t)
  have h₂ := congrArg (j * ·) (replace_pair b c a t)
  have h₃ := congrArg (k * ·) (replace_pair c a b t)
  rw [← maj_symm a b c] at h₂
  rw [maj_symm c a b] at h₃
  simp only [move, Weights.response]
  linarith only [h₁,h₂,h₃]

#print axioms move_response
end N18.Majority
