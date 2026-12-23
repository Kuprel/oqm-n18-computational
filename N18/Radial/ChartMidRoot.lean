import N18.Radial.ChartMidWaveBound

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


open Real

def root (x : ℚ) : ℤ := Nat.sqrt ⌊x * (unit:ℚ)^2⌋₊

theorem root_bounds {x : ℚ} (hx : 0 ≤ x) :
    (root x:ℝ)^2 ≤ (x:ℝ) * unit^2 ∧
    (x:ℝ) * unit^2 < ((root x:ℝ)+1)^2 := by
  let y := x * (unit:ℚ)^2
  have hy : 0 ≤ y := by unfold y; positivity
  have h : (((Nat.sqrt ⌊y⌋₊)^2:ℕ):ℚ) ≤ y :=
    (Nat.cast_le.mpr (Nat.sqrt_le' _)).trans (Nat.floor_le hy)
  have q : y < (((Nat.sqrt ⌊y⌋₊ + 1)^2:ℕ):ℚ) :=
    (Nat.floor_lt hy).mp (Nat.lt_succ_sqrt' _)
  unfold root
  exact ⟨by exact_mod_cast h,by exact_mod_cast q⟩

theorem root_error (x : ℚ) (hx : 0 ≤ x) :
    Near (root x) (sqrt x) 1 := by
  obtain ⟨h,l⟩ := root_bounds hx
  have h₀ := unit_cast
  have ht : 0 ≤ (root x:ℝ) := by unfold root; positivity
  have hu : 0 ≤ (x:ℝ) := Rat.cast_nonneg.mpr hx
  have e : ((sqrt (x:ℝ))*unit)^2 = (x:ℝ) * unit^2 := by rw [mul_pow,sq_sqrt hu]
  rw [← e] at h l
  have a := (sq_le_sq₀ ht (by positivity)).mp h
  have b := (sq_lt_sq₀ (by positivity) (by positivity)).mp l
  rw [Near,abs_le,real,tick]
  constructor <;> field_simp <;> linarith only [a,b]

end
end N18.Radial.MidCalc
