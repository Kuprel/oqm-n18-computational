import N18.Majority.Eccentricity
import N18.Majority.Longitude

/-! # Chord bounds including the displacement in longitude -/
noncomputable section
namespace N18.Majority
open Real Quadrature
open Harmonic (Mix M U H prob u_pos m_pos)

variable {b : Budget} {g : Spec} {m : ℕ}

theorem Budget.turn_le (h : b.check g = true) (hm : 500 ≤ m) (hw : g.south.length = 2*m) :
    5*step m ≤ prob b.turn := by
  simp only [check,decide_eq_true_eq,hw] at h
  have k := Nat.cast_le (α:=ℝ) |>.mpr h.1
  push_cast at k
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hM := m_pos
  unfold step prob
  field_simp
  linarith only [k,mul_le_mul_of_nonneg_right (show π ≤ 315/100 by linarith [pi_lt_d2]) hM.le]

theorem Budget.chord_le (h : b.check g = true) :
    (prob b.spread)^2+(101/100*prob b.turn)^2 ≤ (prob b.chord)^2 := by
  simp only [check,decide_eq_true_eq] at h
  have k := Nat.cast_le (α:=ℝ) |>.mpr h.2.1
  push_cast at k
  have hM := m_pos
  unfold prob
  field_simp
  linarith only [k]

theorem Budget.pays (h : b.check g = true) :
    prob b.chord + 101/100*(prob b.tilt+2/M) +
      103/100*(15/100*prob b.bias+5/M) + 11/M +
      (prob b.bias+14/100*prob b.spread) + 244/H ≤ prob g.eps := by
  simp only [check,decide_eq_true_eq] at h
  have k := Nat.cast_le (α:=ℝ) |>.mpr h.2.2.1
  push_cast at k
  norm_num [prob,H,M]
  linarith only [k, Nat.cast_nonneg (α:=ℝ) b.tilt,Nat.cast_nonneg (α:=ℝ) b.bias,
    Nat.cast_nonneg (α:=ℝ) b.spread]

theorem chord_sq (θ : ℝ) : 2*(1-cos θ) ≤ θ^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (show |sin (θ/2)| ≤ |θ/2| from abs_sin_le_abs) 2
  rw [sq_abs,sq_abs] at h
  have e := cos_two_mul_eq_one_sub (θ/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  linarith only [h,e]

theorem radial_sq {θ φ y w L : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1)
    (_hw : 0 ≤ w) (hw' : w ≤ 101/100) (ht : |θ-φ| ≤ L) :
    (w*cos φ-y*cos θ)^2 ≤ (w-y)^2+(101/100*L)^2 := by
  have eq :
      (w*cos φ-y*cos θ)^2+(w*sin φ-y*sin θ)^2 =
      (w-y)^2+w*y*(2*(1-cos (θ-φ))) := by
    rw [cos_sub]
    linear_combination w^2*(sin_sq_add_cos_sq φ)+y^2*(sin_sq_add_cos_sq θ)
  have hu : w*y ≤ (101/100)^2 := by
    exact (mul_le_mul hw' hy' hy (by norm_num)).trans (by norm_num)
  have hL := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hL
  have k := mul_le_mul hu ((chord_sq _).trans hL)
    (show 0 ≤ 2*(1-cos (θ-φ)) by linarith only [cos_le_one (θ-φ)]) (sq_nonneg _)
  linarith only [eq,k,sq_nonneg (w*sin φ-y*sin θ)]

theorem move_direction {t v s z r y w θ φ : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (he : t^2+v^2 = 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 101/100) (ht : |θ-φ| ≤ prob b.turn)
    (hx : (r-z)^2+(w-y)^2 ≤ (prob b.spread)^2) (hb : b.check g = true) :
    |(t*r+s*v*w*cos φ)-(t*z+s*v*y*cos θ)| ≤ prob b.chord := by
  have hu : t^2+(s*v)^2 ≤ (1:ℝ)^2 := by
    rw [mul_pow]
    linarith only [he,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' 2) (sq_nonneg v)]
  have hd : (r-z)^2+(w*cos φ-y*cos θ)^2 ≤ (prob b.chord)^2 := by
    linarith only [hx,Budget.chord_le hb,radial_sq hy hy' hw hw' ht]
  have ha := cov_bound hu hd zero_le_one (prob_nonneg _)
  rw [one_mul] at ha
  convert ha using 2
  ring

#print axioms move_direction
end N18.Majority
