import N18.Majority.Gain

/-!
# From integer cosine tests to exact node coordinates

The common dilation is applied after dividing by the two moment
factors. Keeping their denominators in the test avoids divisions by
small sine values.
-/
noncomputable section
namespace N18.Majority.Compass
open Real Five Quadrature
open Fence (dil)
open Harmonic (U Ray u_pos)
open Harmonic.Angle (B cosine b_pos cosine_gap)

def dec (z : ℤ) : ℝ := (z:ℝ)/B

def difference (x c q r s : ℝ) := 3*q*c - x*dil*(2*r+1)*s

theorem difference_ok {x c q r s : ℤ} (h : accurate x c q r s = true) :
    |difference ((x:ℝ)/U) (dec c) (dec q) (dec r) (dec s)| ≤ 2/U := by
  let v := 3*q*c*U*100000-x*100004*(2*r+B)*s
  have ht : -(2*(B:ℤ)^2*100000) ≤ v ∧ v ≤ 2*(B:ℤ)^2*100000 := of_decide_eq_true h
  have hv : |(v:ℝ)| ≤ 2*(B:ℝ)^2*100000 := by
    rw [abs_le]
    exact_mod_cast ht
  let D := (B:ℝ)^2*U*100000
  have hp : 0 < D := by unfold D;have := b_pos;have := u_pos;positivity
  have e : (v:ℝ) = difference ((x:ℝ)/U) (dec c) (dec q) (dec r) (dec s)*D := by
    unfold v difference dec dil D
    push_cast
    have := b_pos
    have := u_pos
    field_simp
  rw [e,abs_mul,abs_of_pos hp] at hv
  apply le_of_mul_le_mul_right _ hp
  exact hv.trans_eq (by unfold D;have := u_pos;field_simp)

theorem product_gap {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |a-c| ≤ 5/B) (hd : |b-d| ≤ 5/B) :
    |a*b-c*d| ≤ 15/B := by
  have he : |d| ≤ 2 := by
    have h := abs_le.mp hd
    have p : (5:ℝ)/B ≤ 1 := by norm_num [B]
    rw [abs_le]
    constructor <;> linarith only [p,h.1,h.2,(abs_le.mp hb).1,(abs_le.mp hb).2]
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  have f := mul_le_mul ha hd (abs_nonneg _) zero_le_one
  have g := mul_le_mul hc he (abs_nonneg _) (by have := b_pos;positivity)
  exact (add_le_add f g).trans_eq (by ring)

theorem transfer_gap {x c q r s k u v w : ℝ} (hx : |x| ≤ 1)
    (hc : |c| ≤ 1) (hq : |q| ≤ 1) (hr : |r| ≤ 1) (hs : |s| ≤ 1)
    (h₁ : |c-k| ≤ 5/B) (h₂ : |q-u| ≤ 5/B) (h₃ : |r-v| ≤ 5/B)
    (h₄ : |s-w| ≤ 5/B) (he : |difference x k u v w| ≤ 2/U) :
    |difference x c q r s| ≤ (5/2)/U := by
  have p := product_gap hq hc h₂ h₁
  have q' := product_gap hr hs h₃ h₄
  have hd : |x*dil| ≤ 2 := by
    rw [abs_mul,abs_of_pos (by norm_num [dil] : 0 < dil)]
    exact (mul_le_of_le_one_left (by norm_num [dil]) hx).trans (by norm_num [dil])
  have hb : |2*(r*s-v*w)+(s-w)| ≤ 35/B := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact (add_le_add (mul_le_mul_of_nonneg_left q' (by norm_num : (0:ℝ) ≤ 2)) h₄).trans_eq (by ring)
  have f := mul_le_mul hd hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  rw [← abs_mul] at f
  have eq : difference x c q r s = difference x k u v w + 3*(q*c-u*k) -
      x*dil*(2*(r*s-v*w)+(s-w)) := by unfold difference;ring
  rw [eq]
  have hg := add_le_add (add_le_add he (mul_le_mul_of_nonneg_left p
    (by norm_num : (0:ℝ) ≤ 3))) f
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 3),← abs_mul] at hg
  refine (abs_sub ..).trans ((add_le_add_left (abs_add_le ..) _).trans (hg.trans ?_))
  norm_num [B,U]

theorem division_ok {x c q r s f : ℝ}
    (hg : |difference x c q r s| ≤ (5/2)/U)
    (he : 3*q*f = dil*(2*r+1)*s) (hp : 0 < f)
    (hl : 5/2 ≤ dil*(2*r+1)*s) : |c/f-x| ≤ 1/U := by
  have h : 0 < dil*(2*r+1)*s := by linarith
  have e : (c/f-x)*(dil*(2*r+1)*s) = difference x c q r s := by
    rw [sub_mul,← he,show c/f*(3*q*f)=3*q*c by field_simp]
    unfold difference
    linear_combination -x*he
  apply le_of_mul_le_mul_right _ h
  rw [← abs_of_pos h,← abs_mul,e,abs_of_pos h]
  exact hg.trans (by rw [div_mul_eq_mul_div,one_mul];exact div_le_div_of_nonneg_right hl u_pos.le)

end N18.Majority.Compass
