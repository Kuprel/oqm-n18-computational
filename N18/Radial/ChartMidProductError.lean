import N18.Radial.ChartMidWideProduct

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


theorem unit_pos : (0:ℤ) < unit := by decide

theorem product_gap (x y : ℤ) : |product x y * unit - x*y| ≤ unit := by
  unfold product
  dsimp only
  split
  · next h =>
    rw [nat_product h.1 h.2,← Int.natAbs_mul]
    have k {z : ℤ} (hz : 0 ≤ z) :
        |Int.ofNat (z.natAbs / 144115188075855872) * unit - z| ≤ unit := by
      have e := Nat.mod_add_div z.natAbs 144115188075855872
      have m := Nat.mod_lt z.natAbs (show 0 < 144115188075855872 by decide)
      rw [abs_le,unit,Int.ofNat_eq_natCast]
      omega
    split
    · next e =>
      simp only [beq_iff_eq,decide_eq_decide] at e
      apply k
      rcases lt_or_ge x 0 with hx|hx
      · exact mul_nonneg_of_nonpos_of_nonpos hx.le (e.mp hx).le
      · exact mul_nonneg hx (le_of_not_gt (mt e.mpr hx.not_gt))
    · next e =>
      simp only [beq_iff_eq,decide_eq_decide] at e
      have hz : 0 ≤ -(x*y) := by
        apply neg_nonneg.mpr
        rcases lt_or_ge x 0 with hx|hx
        · exact mul_nonpos_of_nonpos_of_nonneg hx.le
            (le_of_not_gt (fun hy => e (iff_of_true hx hy)))
        · exact mul_nonpos_of_nonneg_of_nonpos hx
            (le_of_lt (by by_contra hy; exact e (iff_of_false hx.not_gt hy)))
      have q := k hz
      rw [Int.natAbs_neg] at q
      rw [neg_mul,← abs_neg,neg_sub,sub_neg_eq_add,add_comm]
      rwa [sub_neg_eq_add] at q
  · rw [abs_le,unit]
    omega

def real (x : ℤ) : ℝ := x / (unit:ℝ)
def tick : ℝ := 1 / (unit:ℝ)
theorem unit_cast : (0:ℝ) < unit := by exact_mod_cast unit_pos
theorem tick_pos : 0 < tick := one_div_pos.mpr unit_cast

theorem product_real (x y : ℤ) : |real (product x y) - real x * real y| ≤ tick := by
  have h : |(product x y:ℝ) * unit - x*y| ≤ (unit:ℝ) := by exact_mod_cast product_gap x y
  unfold real tick
  have h₀ := unit_cast
  rw [abs_le] at h ⊢
  constructor <;> field_simp <;> linarith only [h.1,h.2]

end
end N18.Radial.MidCalc
