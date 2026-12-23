import N18.Harmonic.Phys

/-!
# Certifying the rounded first and second harmonics

All the executable tests use the signed integer coordinates. Bounds on
the scale and on the two cosine errors are uniform in the node.
-/
namespace N18.Harmonic.Angle

def pad : ℤ := 24 * (B:ℤ)^2 * U * 10000 * 500000001

def accurate (m j i : ℕ) (v : ℤ) : Bool :=
  let a := 24*(B:ℤ)^2-5*(ticks m j : ℤ)^2
  let e := cosine m i * 24 * B * U * 10000 * 500000001 -
    v*500000000*10001*a
  decide (e.natAbs * 100000000000 ≤ (6*pad).toNat)

noncomputable section
open Real Quadrature

def dilation : ℝ := 10001/10000
theorem dil_ge : 1 ≤ dilation := by norm_num [dilation]

theorem rounding_ok {m j i : ℕ} {v : ℤ} (h : accurate m j i v = true) :
    |(cosine m i:ℝ)/B - (v:ℝ)/U*shrink*dilation*decay ((ticks m j:ℝ)/B)| ≤
      6/100000000000 := by
  let a := 24*(B:ℤ)^2-5*(ticks m j : ℤ)^2
  let e := cosine m i * 24 * B * U * 10000 * 500000001 -
    v*500000000*10001*a
  have he : (e.natAbs:ℤ)*100000000000 ≤ 6*pad := by
    have hv : e.natAbs * 100000000000 ≤ (6*pad).toNat := of_decide_eq_true h
    have ha := Int.ofNat_le.mpr hv
    rw [Int.toNat_of_nonneg (by norm_num [pad,B])] at ha
    exact_mod_cast ha
  rw [Int.natCast_natAbs] at he
  have hd : |(e:ℝ)| * 100000000000 ≤ 6*(pad:ℝ) := by exact_mod_cast he
  have hp : 0 < (pad:ℝ) := by norm_num [pad,B,U]
  have h₁ : (e:ℝ) = ((cosine m i:ℝ)/B - (v:ℝ)/U*shrink*dilation*
      decay ((ticks m j:ℝ)/B)) * pad := by
    unfold e a pad shrink dilation decay
    push_cast
    rw [u_val]
    have := b_pos
    field_simp
  rw [h₁,abs_mul,abs_of_pos hp] at hd
  rw [le_div_iff₀ (by norm_num)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hd]

theorem ratio_ok {m j i : ℕ} {v : ℤ} (h : accurate m j i v = true)
    (hm : 0 < m) (hi : i ≤ 8*m) (hj : j ≤ 8*m)
    (hw : |(j:ℝ)*step m| ≤ 1/100) (hv : |(v:ℝ)/U| ≤ 1) :
    |approx dilation (j*step m) (i*step m) - shrink*((v:ℝ)/U)| ≤ 7/100000000000 := by
  let x := (j:ℝ)*step m
  let y := (ticks m j:ℝ)/B
  let z := (v:ℝ)/U*shrink*dilation
  have hx : |x| ≤ 1/100 := hw
  have hy : |y| ≤ 7 := tick_small hm hj
  have hz : |z| ≤ 2 := by
    unfold z
    rw [abs_mul,abs_mul,abs_of_pos shrink_pos,abs_of_pos (lt_of_lt_of_le zero_lt_one dil_ge)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv shrink_pos.le)
      (zero_le_one.trans dil_ge)).trans ?_
    norm_num [shrink,dilation]
  have ht : |x-y| ≤ 3/B := tick_bound hm hj
  have h₁ : |x^2-y^2| ≤ 24/B := by
    rw [sq_sub_sq,abs_mul]
    have ha := (abs_add_le x y).trans (add_le_add hx hy)
    refine (mul_le_mul ha ht (abs_nonneg _) (by norm_num)).trans ?_
    norm_num [B]
  have h₂ : |z*(decay y-decay x)| ≤ 10/B := by
    rw [show decay y - decay x = 5/24*(x^2-y^2) by unfold decay;ring,abs_mul,abs_mul (5/24:ℝ)]
    refine (mul_le_mul hz (mul_le_mul_of_nonneg_left h₁ (abs_nonneg (5/24:ℝ)))
      (by positivity) (by norm_num)).trans ?_
    norm_num [B]
  have hc := cosine_gap hm hi
  have hp : |cos (i*step m) - z*decay x| ≤ 61/1000000000000 := by
    have he : |(cosine m i:ℝ)/B - z*decay y| ≤ 6/100000000000 := rounding_ok h
    have e : cos (i*step m)-z*decay x = (cos (i*step m)-(cosine m i:ℝ)/B) +
      ((cosine m i:ℝ)/B - z*decay y) + z*(decay y-decay x) := by ring
    rw [e]
    refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add hc he)) h₂).trans ?_)
    norm_num [B]
  have hl : (999:ℝ)/1000 ≤ decay x := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hs
    unfold decay;linarith only [hs]
  have hd : 999/1000 ≤ dilation*decay x :=
    hl.trans (le_mul_of_one_le_left (by linarith) dil_ge)
  have hd' : 0 < dilation*decay x := by linarith
  change |cos (i*step m)/(dilation*decay x)-shrink*((v:ℝ)/U)| ≤ _
  rw [div_sub' hd'.ne',abs_div,abs_of_pos hd',div_le_iff₀ hd']
  have e : dilation*decay x*(shrink*((v:ℝ)/U)) = z*decay x := by unfold z;ring
  rw [e]
  exact hp.trans (by linarith only [hd])


end
end N18.Harmonic.Angle
