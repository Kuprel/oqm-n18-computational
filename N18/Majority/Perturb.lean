import N18.Majority.ArcLength

/-! # A uniform error bound on one signed branch of a projection -/
noncomputable section
namespace N18.Majority
open Real Quadrature
open Harmonic (Mix M U H Dir Ray prob u_pos m_pos)
open Fence (dil)

variable {b : Budget} {g : Spec} {m : ℕ} {v : Model}
  {t u s c z y θ t' u' s' c' z' y' φ x : ℝ}

theorem times_bounded {a b x y : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) :
    |a*b| ≤ x*y := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem horizontal {z w s φ : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hq : z^2+w^2 ≤ (101/100)^2) :
    z^2+(s*w*cos φ)^2 ≤ (101/100)^2 := by
  have hp := times_bounded (show |s| ≤ 1 by rwa [abs_of_nonneg hs]) (abs_cos_le_one φ)
  rw [one_mul] at hp
  have he := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at he
  rw [show s*w*cos φ = s*cos φ*w by ring,mul_pow]
  linarith only [hq,mul_le_mul_of_nonneg_right he (sq_nonneg w)]

theorem move_tilt (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hq : z'^2+y'^2 ≤ (101/100)^2)
    (ht : (t'-t)^2+(u'-u)^2 ≤ (prob b.tilt+2/M)^2) :
    |(t'*z'+s*u'*y'*cos φ)-(t*z'+s*u*y'*cos φ)| ≤
      101/100*(prob b.tilt+2/M) := by
  have h := cov_bound (horizontal (φ:=φ) hs hs' hq) ht (by norm_num)
    (add_nonneg (prob_nonneg _) (by positivity))
  convert h using 2
  ring

theorem move_bias (hs : |s'-s| ≤ 15/100*prob b.bias+5/M)
    (hu : |u'| ≤ 101/100) (hy : |y'| ≤ 101/100) :
    |(t'*z'+s'*u'*y'*cos φ)-(t'*z'+s*u'*y'*cos φ)| ≤
      103/100*(15/100*prob b.bias+5/M) := by
  have hc : |u'*y'*cos φ| ≤ 103/100 :=
    (times_bounded (times_bounded hu hy) (abs_cos_le_one _)).trans (by norm_num)
  have h := times_bounded hc hs
  convert h using 2
  ring

theorem move_scale (hs : 0 ≤ s') (hs' : s' ≤ 1)
    (hu : |u'| ≤ 101/100) (hy : |y'| ≤ 101/100)
    (hx : |dil*x-cos φ| ≤ 1/100000) :
    |projection s' t' u' z' y' x-(t'*z'+s'*u'*y'*cos φ)| ≤ 11/(M:ℝ) := by
  have hc : |s'*u'*y'| ≤ 103/100 :=
    (times_bounded (times_bounded (show |s'| ≤ 1 by rwa [abs_of_nonneg hs]) hu) hy).trans
      (by norm_num)
  have h := (times_bounded hc hx).trans (show (103:ℝ)/100*(1/100000) ≤ 11/M by norm_num [M])
  rw [show projection s' t' u' z' y' x-(t'*z'+s'*u'*y'*cos φ) =
    s'*u'*y'*(dil*x-cos φ) by unfold projection; ring]
  exact h

theorem move_offset (hc : 0 ≤ c) (hc' : c ≤ 14/100)
    (hd : |c'-c| ≤ prob b.bias)
    (hz : 0 ≤ z') (hz' : z' ≤ 1) (he : (z'-z)^2+(y'-y)^2 ≤ (prob b.spread)^2) :
    |c'*z'-c*z| ≤ prob b.bias+14/100*prob b.spread := by
  have ht := unit_sq (show (z'-z)^2 ≤ (prob b.spread)^2 by
    linarith only [he,sq_nonneg (y'-y)]) (prob_nonneg _)
  have h := times_bounded hd (show |z'| ≤ 1 by rwa [abs_of_nonneg hz])
  rw [mul_one] at h
  have k := times_bounded (show |c| ≤ 14/100 by rwa [abs_of_nonneg hc]) ht
  rw [show c'*z'-c*z = (c'-c)*z'+c*(z'-z) by ring]
  exact (abs_add_le ..).trans (add_le_add h k)

def spin (s t u z y θ : ℝ) := t*z+s*u*y*cos θ

theorem move_all (hb : b.check g = true)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hp : 0 ≤ s') (hp' : s' ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 14/100) (hd : |c'-c| ≤ prob b.bias)
    (hf : |s'-s| ≤ 15/100*prob b.bias+5/M)
    (hu : |u'| ≤ 101/100) (ht : (t'-t)^2+(u'-u)^2 ≤ (prob b.tilt+2/M)^2)
    (he : t^2+u^2=1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hw : 0 ≤ y') (hw' : y' ≤ 101/100)
    (hz : 0 ≤ z') (hz' : z' ≤ 1) (hq : z'^2+y'^2 ≤ (101/100)^2)
    (hr : (z'-z)^2+(y'-y)^2 ≤ (prob b.spread)^2)
    (ha : |θ-φ| ≤ prob b.turn)
    (hx : |dil*x-cos φ| ≤ 1/100000) (j : Bool) :
    oriented j (projection s' t' u' z' y' x)-c'*z'+244/H-prob g.eps ≤
      oriented j (spin s t u z y θ)-c*z := by
  have hw₁ : |y'| ≤ 101/100 := by rwa [abs_of_nonneg hw]
  have h₁ := abs_le.mp (move_direction hs hs' he hy hy' hw hw' ha hr hb)
  have h₂ := abs_le.mp (move_tilt (φ:=φ) hs hs' hq ht)
  have h₃ := abs_le.mp (move_bias (φ:=φ) (t':=t') (z':=z') hf hu hw₁)
  have h₄ := abs_le.mp (move_scale (t':=t') (z':=z') hp hp' hu hw₁ hx)
  have h₅ := abs_le.mp (move_offset hc hc' hd hz hz' hr)
  unfold oriented spin
  split <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,Budget.pays hb]

#print axioms move_all
end N18.Majority
