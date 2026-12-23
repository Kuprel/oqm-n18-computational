import N18.Radial.Bands

namespace N18.Interpolation.Chord
open Real Set
noncomputable section

/-- Unequal endpoint margins. The interpolation loss can be charged against
both margins with weights depending on the point being tested. -/
theorem unequal {g : ℝ → ℝ} {a b K R u v x : ℝ}
    (h : Support g K a b) (ha : g a ≤ R - u^2) (hb : g b ≤ R - v^2)
    (hk : K*(b-a)^2/2 ≤ (u+v)^2) (hx : x ∈ Icc a b) : g x ≤ R := by
  have hab := hx.1.trans hx.2
  rcases hab.eq_or_lt with he|he
  · have eq := le_antisymm hx.2 (he ▸ hx.1 : b ≤ x)
    rw [eq]
    linarith only [hb, sq_nonneg v]
  let t := (x-a)/(b-a)
  have hd := sub_pos.mpr he
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have ht' : 0 ≤ 1-t :=
    sub_nonneg.mpr ((div_le_one hd).2 (by linarith only [hx.2]))
  have eq : (1-t)*a + t*b = x := by
    unfold t
    field_simp
    ring
  obtain ⟨f,d,e,hf,fa,fb,hc,hder⟩ := h x hx
  have cv := (corrected hc hder).2 (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    ht' ht (by ring)
  simp only [smul_eq_mul] at cv
  rw [hf, ← eq]
  linarith only [cv,mul_le_mul_of_nonneg_left (fa.trans ha) ht',
    mul_le_mul_of_nonneg_left (fb.trans hb) ht,
    mul_le_mul_of_nonneg_left hk (mul_nonneg ht' ht), sq_nonneg ((1-t)*u-t*v)]

def sampled (g : ℝ → ℝ) (margin l r : ℝ) : Prop :=
  g l ≤ -margin ∧ g r ≤ -margin

/-- The angular grids on the two faces need not coincide. -/
theorem independent_angles {g : ℝ → ℝ → ℝ} {a b l r j k K L M A B R u v x y : ℝ}
    (hc : Support (fun c => g c y) K a b)
    (hl : Support (g a) L l r) (hr : Support (g b) M j k)
    (nl : 0 ≤ L) (nr : 0 ≤ M)
    (sa : sampled (g a) A l r) (sb : sampled (g b) B j k)
    (hal : -A+L*(r-l)^2/8 ≤ R-u^2) (hbr : -B+M*(k-j)^2/8 ≤ R-v^2)
    (hk : K*(b-a)^2/2 ≤ (u+v)^2)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc l r) (hz : y ∈ Icc j k) :
    g x y ≤ R :=
  unequal (g := fun c => g c y) (x := x) hc ((segment hl nl sa.1 sa.2 hy).trans hal)
    ((segment hr nr sb.1 sb.2 hz).trans hbr) hk hx

theorem outer {g : ℝ → ℝ → ℝ} {l r j k x y : ℝ}
    (hc : Support (fun c => g c y) (131/20) (3/100) (3/50))
    (hl : Support (g (3/100)) (18/5) l r) (hr : Support (g (3/50)) (271/100) j k)
    (sa : sampled (g (3/100)) (1/500) l r) (sb : sampled (g (3/50)) (1/1250) j k)
    (al : r-l ≤ 37/1000) (ar : k-j ≤ 37/1000)
    (hx : x ∈ Icc (3/100:ℝ) (3/50)) (hy : y ∈ Icc l r) (hz : y ∈ Icc j k) :
    g x y ≤ -1/200000 := by
  have L := pow_le_pow_left₀ (sub_nonneg.mpr (hy.1.trans hy.2)) al 2
  have M := pow_le_pow_left₀ (sub_nonneg.mpr (hz.1.trans hz.2)) ar 2
  exact independent_angles (u := 371/10000) (v := 174/10000) hc hl hr
    (by norm_num) (by norm_num) sa sb (by linarith only [L]) (by linarith only [M])
    (by norm_num) hx hy hz

theorem inner {g : ℝ → ℝ → ℝ} {l r j k x y : ℝ}
    (hc : Support (fun c => g c y) (131/20) (3/100) (3/50))
    (hl : Support (g (3/100)) (18/5) l r) (hr : Support (g (3/50)) (271/100) j k)
    (sa : sampled (g (3/100)) (1/500) l r) (sb : sampled (g (3/50)) (1/2300) j k)
    (al : r-l ≤ 37/1000) (ar : k-j ≤ 19/1000)
    (hx : x ∈ Icc (3/100:ℝ) (3/50)) (hy : y ∈ Icc l r) (hz : y ∈ Icc j k) :
    g x y ≤ -1/200000 := by
  have L := pow_le_pow_left₀ (sub_nonneg.mpr (hy.1.trans hy.2)) al 2
  have M := pow_le_pow_left₀ (sub_nonneg.mpr (hz.1.trans hz.2)) ar 2
  exact independent_angles (u := 371/10000) (v := 174/10000) hc hl hr
    (by norm_num) (by norm_num) sa sb (by linarith only [L]) (by linarith only [M])
    (by norm_num) hx hy hz

end
end N18.Interpolation.Chord
