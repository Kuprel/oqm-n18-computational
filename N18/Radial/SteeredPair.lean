import N18.Radial.Interpolation
import Mathlib.Tactic.LinearCombination

namespace N18.Interpolation
noncomputable section

variable {p : ℝ} (h : 1/2 ≤ p) (h' : p < 1)

theorem gram (w v : Direction) :
    w.z^2 - 2 * dot w v * v.z * w.z + v.z^2 + dot w v ^ 2 - 1 ≤ 0 := by
  have eq : w.z^2 - 2 * dot w v * v.z * w.z + v.z^2 + dot w v ^ 2 - 1 =
      -(w.x*v.y - w.y*v.x)^2 := by
    unfold dot
    linear_combination (v.x^2+v.y^2)*w.unit + (1-w.z^2)*v.unit
  rw [eq]
  exact neg_nonpos.mpr (sq_nonneg _)

theorem weighted_direction (u : Direction) (a : Bool) :
    let w := conditional h h' u a
    den p u a * w.x = sign a * scale p * u.x ∧
    den p u a * w.y = -sign a * scale p * u.y ∧
    den p u a * w.z = bias p + sign a * u.z := by
  by_cases hp : 1/2 < p
  · have hd := (den_pos hp h' u a).ne'
    simp only [conditional, dif_pos hp, steer]
    field_simp
    simp
  · have he : p = 1/2 := le_antisymm (le_of_not_gt hp) h
    subst p
    have hs : scale (1/2) = 1 := by
      unfold scale
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num, mul_assoc, ← sq, Real.sq_sqrt (by norm_num)]
      norm_num
    norm_num [conditional, den, bias, hs]

theorem conditional_tilt (u : Direction) (a : Bool) :
    let r := (conditional h h' u a).z
    0 < 1 - bias p * r ∧ sign a * u.z = (r - bias p)/(1 - bias p * r) := by
  let r := (conditional h h' u a).z
  have hr : 0 < 1 - bias p * r := by
    have hh : 0 ≤ bias p := by unfold bias; linarith
    have h1 : bias p < 1 := by unfold bias; linarith
    exact sub_pos.mpr ((mul_le_of_le_one_right hh (conditional h h' u a).z_bounds.2).trans_lt h1)
  refine ⟨hr, (eq_div_iff hr.ne').2 ?_⟩
  have e : den p u a * r = bias p + sign a * u.z := (weighted_direction h h' u a).2.2
  unfold den at e
  change sign a * u.z * (1 - bias p * r) = r - bias p
  linear_combination -e

theorem pair_coords (u : Direction) :
    let a := conditional h h' u true
    let b := conditional h h' u false
    let d := den p u true
    let e := den p u false
    d*a.x + e*b.x = 0 ∧ d*a.y + e*b.y = 0 ∧ d*a.z + e*b.z = 2*bias p := by
  obtain ⟨ax,ay,az⟩ := weighted_direction h h' u true
  obtain ⟨bx,by₁,bz⟩ := weighted_direction h h' u false
  dsimp only
  rw [ax,ay,az,bx,by₁,bz]
  norm_num [sign]
  ring

theorem pair_average (u v : Direction) :
    den p u true * dot (conditional h h' u true) v +
      den p u false * dot (conditional h h' u false) v = 2 * bias p * v.z := by
  obtain ⟨hx,hy,hz⟩ := pair_coords h h' u
  unfold dot
  linear_combination v.x*hx + v.y*hy + v.z*hz

theorem pair_spread (u v : Direction) :
    |dot (conditional h h' u true) v + dot (conditional h h' u false) v| ≤
      2 * bias p := by
  let a := conditional h h' u true
  let b := conditional h h' u false
  let d := den p u true
  let e := den p u false
  have hx : d*a.x + e*b.x = 0 := (pair_coords h h' u).1
  have hy : d*a.y + e*b.y = 0 := (pair_coords h h' u).2.1
  have hz : d*a.z + e*b.z = 2*bias p := (pair_coords h h' u).2.2
  have hd : d+e=2 := by
    simp only [d,e,den,sign, Bool.false_eq_true, if_false, if_true]
    ring
  have he : d*e ≤ 1 := by nlinarith [sq_nonneg (d-e)]
  have hm : (d*a.x + e*b.x)^2 + (d*a.y + e*b.y)^2 + (d*a.z + e*b.z)^2 =
      (d+e)^2 - d*e*(2-2*dot a b) := by
    unfold dot
    linear_combination d^2*a.unit + e^2*b.unit
  rw [hx,hy,hz,hd] at hm
  have hlen : 2 + 2*dot a b ≤ (2*bias p)^2 := by
    have hl : 0 ≤ 2-2*dot a b := by linarith [(dot_bounds a b).2]
    linarith only [hm, mul_le_of_le_one_left hl he]
  let q := dot a v + dot b v
  have hs : 0 ≤ (a.x+b.x-q*v.x)^2 + (a.y+b.y-q*v.y)^2 + (a.z+b.z-q*v.z)^2 :=
    by positivity
  have hid : (a.x+b.x-q*v.x)^2 + (a.y+b.y-q*v.y)^2 + (a.z+b.z-q*v.z)^2 =
      2 + 2*dot a b - q^2 := by
    have eq : q = dot a v + dot b v := rfl
    unfold dot at eq ⊢
    linear_combination a.unit + b.unit + q^2*v.unit + 2*q*eq
  have hn : 0 ≤ 2*bias p := by unfold bias; linarith
  change |q| ≤ 2*bias p
  nlinarith only [hs,hid,hlen,sq_abs q,hn,abs_nonneg q]

end
end N18.Interpolation
