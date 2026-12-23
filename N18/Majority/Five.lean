import N18.Harmonic.Phys
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

/-!
# Five neighboring longitudes

The test functions are products of two shifted cosines with constants
subtracted. Each product has degree two. We interpolate the five real
Fourier coordinates by inverting the evaluations on these five nodes.
-/
noncomputable section
namespace N18.Majority.Five
open Real
abbrev V := Fin 5 → ℝ

def r₁ (a : ℝ) := (2*cos (2*a)+1)/(3*cos a)
def r₂ (a : ℝ) := (2*cos (2*a)+1)*cos (2*a)/3

def pos (a : ℝ) : V := ![-4*a,-2*a,0,2*a,4*a]

def moments (p q y : ℝ) : V :=
  ![1,p*cos y,p*sin y,q*cos (2*y),q*sin (2*y)]

def nodes (a : ℝ) (j : Fin 5) := moments 1 1 (pos a j)
def goal (a y : ℝ) := moments (r₁ a) (r₂ a) y

def eval (v : V) (u w c d : ℝ) :=
  (cos (u-w)/2+c*d)*v 0 + (cos (u+w)*v 3 - sin (u+w)*v 4)/2 -
    d*(cos u*v 1 - sin u*v 2) - c*(cos w*v 1 - sin w*v 2)

def expect (p q y u w c d : ℝ) :=
  (cos (u-w)/2+c*d) + q*cos (2*y+(u+w))/2 -
    d*p*cos (y+u) - c*p*cos (y+w)

theorem eval_moments (p q y u w c d : ℝ) :
    eval (moments p q y) u w c d = expect p q y u w c d := by
  simp [eval,moments,expect,cos_add]
  ring

theorem expect_one (y u w c d : ℝ) :
    expect 1 1 y u w c d = (cos (y+u)-c)*(cos (y+w)-d) := by
  have h := Real.cos_add_cos (y+u+(y+w)) (y+u-(y+w))
  rw [show (y+u+(y+w)+(y+u-(y+w)))/2 = y+u by ring,
    show (y+u+(y+w)-(y+u-(y+w)))/2 = y+w by ring,
    show y+u+(y+w)=2*y+(u+w) by ring,show y+u-(y+w)=u-w by ring] at h
  unfold expect
  linarith only [h]

def test (a : ℝ) (v : V) : V :=
  ![eval v (-a) (-a) (cos a) (cos (3*a)),
    -eval v 0 (-a) (cos (4*a)) (cos a),
    eval v 0 0 (cos (2*a)) (cos (4*a)),
    -eval v 0 a (cos (4*a)) (cos a),
    eval v a a (cos a) (cos (3*a))]

def good (a : ℝ) := 0 < a ∧ 5*a < π/2

theorem test_vector (a p q y : ℝ) :
    test a (moments p q y) =
    ![expect p q y (-a) (-a) (cos a) (cos (3*a)),
      -expect p q y 0 (-a) (cos (4*a)) (cos a),
      expect p q y 0 0 (cos (2*a)) (cos (4*a)),
      -expect p q y 0 a (cos (4*a)) (cos a),
      expect p q y a a (cos a) (cos (3*a))] := by
  simp only [test,eval_moments]

theorem test_node (a : ℝ) (j : Fin 5) :
    test a (nodes a j) =
      ![(cos (pos a j-a)-cos a)*(cos (pos a j-a)-cos (3*a)),
        -((cos (pos a j)-cos (4*a))*(cos (pos a j-a)-cos a)),
        (cos (pos a j)-cos (2*a))*(cos (pos a j)-cos (4*a)),
        -((cos (pos a j)-cos (4*a))*(cos (pos a j+a)-cos a)),
        (cos (pos a j+a)-cos a)*(cos (pos a j+a)-cos (3*a))] := by
  simp only [nodes,test_vector,expect_one,add_zero,sub_eq_add_neg]

theorem falls {a : ℝ} (ha : good a) {i j : ℝ} (hi : 0 ≤ i) (h : i < j) (hj : j ≤ 5) :
    cos (j*a) < cos (i*a) := by
  have h1 := ha.1
  have h2 := ha.2
  exact cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_right hj h1.le,h2,pi_pos])
    (mul_lt_mul_of_pos_right h h1)

def outerD (a : ℝ) := (cos (5*a)-cos a)*(cos (5*a)-cos (3*a))
def innerD (a : ℝ) := -((cos (2*a)-cos (4*a))*(cos (3*a)-cos a))
def centerD (a : ℝ) := (1-cos (2*a))*(1-cos (4*a))
def diag (a : ℝ) : V := ![outerD a,innerD a,centerD a,innerD a,outerD a]

theorem diag_pos {a : ℝ} (ha : good a) (j : Fin 5) : 0 < diag a j := by
  have h₀ : cos (2*a) < 1 := by simpa using falls ha (i:=0) (j:=2) (by norm_num) (by norm_num) (by norm_num)
  have h₁ : cos (3*a) < cos a := by simpa using falls ha (i:=1) (j:=3) (by norm_num) (by norm_num) (by norm_num)
  have h₂ : cos (4*a) < cos (2*a) := falls ha (by norm_num) (by norm_num) (by norm_num)
  have h₃ : cos (5*a) < cos (3*a) := falls ha (by norm_num) (by norm_num) le_rfl
  have p : 0 < outerD a := mul_pos_of_neg_of_neg (sub_neg.mpr (h₃.trans h₁)) (sub_neg.mpr h₃)
  have q : 0 < innerD a := neg_pos.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr h₂) (sub_neg.mpr h₁))
  have r : 0 < centerD a := mul_pos (sub_pos.mpr h₀) (sub_pos.mpr (h₂.trans h₀))
  fin_cases j <;> simp [diag,p,q,r]

theorem diagonal (a : ℝ) (i j : Fin 5) :
    test a (nodes a j) i = if i=j then diag a i else 0 := by
  rw [test_node]
  fin_cases j <;> fin_cases i <;>
    norm_num [pos,diag,outerD,innerD,centerD,show -(4*a)-a = -(5*a) by ring,
      show -(4*a)+a = -(3*a) by ring,show -(2*a)-a = -(3*a) by ring,show -(2*a)+a = -a by ring,
      show 2*a-a = a by ring,show 2*a+a = 3*a by ring,show 4*a-a = 3*a by ring,
      show 4*a+a = 5*a by ring]

end N18.Majority.Five
