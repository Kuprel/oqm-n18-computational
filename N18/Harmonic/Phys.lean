import N18.Harmonic.Series

/-!
# Rounding directions to integers
-/
namespace N18.Harmonic.Angle

def B : ℕ := 100000000000000000000
def P : ℕ := 314159265358979323846

def ticks (m i : ℕ) : ℕ := P*i / (4*m)

def magnitude : ℕ := Nat.factorial 48 * B^48

def part (x j : ℕ) : ℤ :=
  (-1:ℤ)^j * ((x:ℤ)^(2*j)) * (B:ℤ)^(48-2*j) *
    (Nat.factorial 48 / (2*j).factorial : ℕ)

def estimate (x : ℕ) : ℤ := ((List.range 24).map (part x)).sum * B / magnitude

def cosine (m i : ℕ) : ℤ := estimate (ticks m i)

noncomputable section
open Real Finset Quadrature

theorem b_pos : 0 < (B:ℝ) := by norm_num [B]
theorem p_bound : (P:ℝ)/B ≤ π ∧ π ≤ ((P:ℝ)+1)/B := by
  norm_num [P,B]
  constructor <;> linarith [pi_lt_d20,pi_gt_d20]

theorem tick_bound {m : ℕ} (hm : 0 < m) {i : ℕ} (hi : i ≤ 8*m) :
    |(i:ℝ)*step m - (ticks m i:ℝ)/B| ≤ 3/B := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have h₁ : (i:ℝ) ≤ 8*m := by exact_mod_cast hi
  have h₂ : (ticks m i:ℝ)*(4*m) ≤ (P:ℝ)*i := by
    exact_mod_cast Nat.div_mul_le_self (P*i) (4*m)
  have h₃ : (P:ℝ)*i ≤ ((ticks m i:ℝ)+1)*(4*m) := by
    suffices P*i ≤ (ticks m i+1)*(4*m) by exact_mod_cast this
    have e := Nat.div_add_mod (P*i) (4*m)
    have g := Nat.mod_lt (P*i) (show 0 < 4*m by omega)
    rw [ticks,Nat.add_mul,Nat.one_mul,Nat.mul_comm _ (4*m)]
    omega
  have pl := (div_le_iff₀ b_pos).mp p_bound.1
  have pr := (le_div_iff₀ b_pos).mp p_bound.2
  have ip : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
  rw [step,abs_le]
  have hb := b_pos
  constructor <;> field_simp <;>
    linarith only [h,h₁,h₂,h₃,mul_le_mul_of_nonneg_right pl ip,mul_le_mul_of_nonneg_right pr ip]

theorem tick_small {m : ℕ} (hm : 0 < m) {i : ℕ} (hi : i ≤ 8*m) :
    |(ticks m i:ℝ)/B| ≤ 7 := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have h₁ : (i:ℝ) ≤ 8*m := by exact_mod_cast hi
  have h₂ : (i:ℝ) * step m ≤ 2 * π := by
    unfold step
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₁ pi_pos.le]
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) b_pos.le)]
  have he := (abs_le.mp (tick_bound hm hi)).1
  have hb : (3:ℝ)/B ≤ 1/10 := by norm_num [B]
  linarith only [he,h₂,hb,pi_lt_d2]

theorem mag_pos : 0 < (magnitude:ℝ) := by
  have := b_pos
  unfold magnitude
  push_cast
  positivity

theorem part_exact (x j : ℕ) (hj : j < 24) :
    (part x j : ℝ) = (magnitude:ℝ) *
      ((-1:ℝ)^j * ((x:ℝ)/B)^(2*j) / (2*j).factorial) := by
  have h : 2*j ≤ 48 := by omega
  have hb := b_pos
  simp only [part,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    Nat.cast_div_charZero (Nat.factorial_dvd_factorial h),magnitude,Nat.cast_mul,
    Nat.cast_pow,div_pow]
  rw [show (B:ℝ)^48 = (B:ℝ)^(48-2*j) * B^(2*j) by rw [← pow_add,Nat.sub_add_cancel h]]
  field_simp

theorem sum_exact (x : ℕ) :
    (((List.range 24).map (part x)).sum : ℝ) = (magnitude:ℝ)*series 24 ((x:ℝ)/B) := by
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Int.cast_sum,
    series,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => part_exact x i (mem_range.mp hi)


theorem estimate_gap (x : ℕ) :
    |series 24 ((x:ℝ)/B) - (estimate x:ℝ)/B| ≤ 1/B := by
  let p : ℤ := ((List.range 24).map (part x)).sum * B
  have hd : 0 < (magnitude:ℤ) := by exact_mod_cast mag_pos
  have h := Int.emod_add_mul_ediv p magnitude
  have l := Int.emod_nonneg p hd.ne'
  have u := Int.emod_lt_of_pos p hd
  have p₁ : (estimate x:ℝ)*magnitude ≤ (p:ℝ) := by
    exact_mod_cast (show estimate x*(magnitude:ℤ) ≤ p by
      rw [mul_comm];change ↑magnitude*(p/↑magnitude) ≤ p;omega)
  have p₂ : (p:ℝ) ≤ (estimate x:ℝ)*magnitude+magnitude := by
    exact_mod_cast (show p ≤ estimate x*(magnitude:ℤ)+magnitude by
      rw [mul_comm];change p ≤ ↑magnitude*(p/↑magnitude)+↑magnitude;omega)
  have hp : (p:ℝ) = (magnitude:ℝ)*series 24 ((x:ℝ)/B)*B := by
    unfold p
    rw [Int.cast_mul,Int.cast_natCast,sum_exact]
  rw [hp] at p₁ p₂
  rw [abs_le]
  have hb := b_pos
  constructor <;> field_simp <;> apply le_of_mul_le_mul_left _ mag_pos <;>
    linarith only [p₁,p₂,mag_pos]

theorem cosine_gap {m : ℕ} (hm : 0 < m) {i : ℕ} (hi : i ≤ 8*m) :
    |cos ((i:ℝ) * step m) - (cosine m i:ℝ)/B| ≤ 5/B := by
  have a := (abs_cos_sub_cos_le _ _).trans (tick_bound hm hi)
  have b : |cos ((ticks m i:ℝ)/B) - series 24 ((ticks m i:ℝ)/B)| ≤ 1/B :=
    series_bound (tick_small hm hi)
  have e := estimate_gap (ticks m i)
  unfold cosine
  have d := abs_le.mp a
  have f := abs_le.mp b
  have g := abs_le.mp e
  rw [abs_le]
  simp only [div_eq_mul_inv] at d f g ⊢
  constructor <;> linarith only [d.1,d.2,f.1,f.2,g.1,g.2]


end
end N18.Harmonic.Angle
