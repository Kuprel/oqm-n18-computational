import N18.Radial.Adaptive

namespace N18.Interpolation.LabelLaw.Ball
open Real Set
noncomputable section

namespace Mesh

def rad (d : ℕ) : ℝ := d/1000000
def arc (x : ℕ) := arcsin ((x:ℝ)/1000000000000)

theorem cos_bound {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    cos z ≤ 1 - z^2/2 + z^4 := by
  refine (cos_le_one_div_sqrt_sq_add_one (by linarith [hz.1,pi_pos])
    (by linarith [hz.2,pi_gt_three])).trans ?_
  apply (div_le_iff₀ (by positivity)).mpr
  have hp : 0 ≤ 1 - z^2/2 + z^4 := by nlinarith [hz.1,hz.2,sq_nonneg (z^2)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  have e : (1 - z^2/2 + z^4)^2 * (z^2+1) =
      1 + 5/4*z^4 + 5/4*z^6 + z^10 := by ring
  rw [e]
  linarith only [show 0 ≤ z^4 by positivity,show 0 ≤ z^6 by positivity,
    show 0 ≤ z^10 by positivity]

def close (x y d : ℕ) : Bool :=
  decide (x ≤ y ∧ y ≤ 1000000000000 ∧ d ≤ 1000000 ∧
    (2*1000000000000^2 + 2*d^4 - (1000000000000*d^2 + 2*x*y))^2 ≤
      4*(1000000000000^2-x^2)*(1000000000000^2-y^2))

theorem close_spec {a b d : ℕ} (hc : close a b d = true) :
    arc a ≤ arc b ∧ arc b - arc a ≤ rad d := by
  obtain ⟨hab,hb,hd,hs⟩ := of_decide_eq_true hc
  have ha := hab.trans hb
  let x : ℝ := a / 1000000000000
  let y : ℝ := b / 1000000000000
  have h₁ : (a:ℝ) ≤ 1000000000000 := by exact_mod_cast ha
  have h₂ : (b:ℝ) ≤ 1000000000000 := by exact_mod_cast hb
  have h₃ : (d:ℝ) ≤ 1000000 := by exact_mod_cast hd
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨by unfold x; positivity,by unfold x; linarith⟩
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨by unfold y; positivity,by unfold y; linarith⟩
  have hu : rad d ∈ Icc (0:ℝ) 1 := ⟨by unfold rad; positivity,by unfold rad; linarith⟩
  have hxy : x ≤ y := div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by norm_num)
  change arcsin x ≤ arcsin y ∧ arcsin y - arcsin x ≤ rad d
  refine ⟨arcsin_le_arcsin hxy,?_⟩
  have hg : 1 - (rad d)^2/2 + (rad d)^4 ≤ cos (arcsin y - arcsin x) := by
    rw [cos_sub,cos_arcsin,cos_arcsin,sin_arcsin (by linarith [hy.1]) hy.2,
      sin_arcsin (by linarith [hx.1]) hx.2]
    by_cases hn : 2*1000000000000^2 + 2*d^4 ≤ 1000000000000*d^2 + 2*a*b
    · have hn' := (Nat.cast_le (α := ℝ)).mpr hn
      push_cast at hn'
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      unfold rad x y
      linarith only [hn']
    have pa : a^2 ≤ 1000000000000^2 := Nat.pow_le_pow_left ha 2
    have pb : b^2 ≤ 1000000000000^2 := Nat.pow_le_pow_left hb 2
    have hm := (Nat.cast_le (α := ℝ)).mpr hs
    rw [Nat.cast_pow,Nat.cast_sub (le_of_not_ge hn),Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub pa,Nat.cast_sub pb] at hm
    push_cast at hm
    have ht : (1 - (rad d)^2/2 + (rad d)^4 - y*x)^2 ≤
        (√(1-y^2)*√(1-x^2))^2 := by
      rw [mul_pow,sq_sqrt (by nlinarith [hy.1,hy.2] : 0 ≤ 1-y^2),
        sq_sqrt (by nlinarith [hx.1,hx.2] : 0 ≤ 1-x^2)]
      unfold rad x y
      linarith only [hm]
    exact sub_le_iff_le_add.mp (le_of_sq_le_sq ht (by positivity))
  by_contra! hw
  have hπ : arcsin y - arcsin x ≤ π := by
    linarith only [arcsin_le_pi_div_two y,arcsin_nonneg.mpr hx.1,pi_pos]
  exact (cos_lt_cos_of_nonneg_of_le_pi hu.1 hπ hw).not_ge ((cos_bound hu).trans hg)

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
