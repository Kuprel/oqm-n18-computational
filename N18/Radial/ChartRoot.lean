import N18.Radial.ChartSealed

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed

def root (a : ℤ) : ℤ := Nat.sqrt (a*unit).toNat

theorem root_bounds {a : ℤ} (ha : 0 ≤ a) :
    (root a:ℝ)^2 ≤ (a:ℝ)*unit ∧ (a:ℝ)*unit < ((root a:ℝ)+1)^2 := by
  have h : 0 ≤ a*unit := mul_nonneg ha unit_pos.le
  have l : (root a)^2 ≤ a*unit := by
    rw [root,← Int.natCast_pow]
    exact (Int.ofNat_le.mpr (Nat.sqrt_le' _)).trans_eq (Int.toNat_of_nonneg h)
  have r : a*unit < (root a+1)^2 := by
    have k := Int.ofNat_lt.mpr (Nat.lt_succ_sqrt' (a*unit).toNat)
    rw [Int.toNat_of_nonneg h,Int.natCast_pow,Nat.cast_succ] at k
    exact k
  exact ⟨by exact_mod_cast l,by exact_mod_cast r⟩

theorem root_ok {a : ℤ} (ha : 0 ≤ a) :
    Real.sqrt (real a) ∈ Icc (real (root a)) (real (root a + 1)) := by
  have h := unit_cast
  obtain ⟨hl,hr⟩ := root_bounds ha
  have r : 0 ≤ root a := Int.natCast_nonneg _
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [real,real,div_pow,div_le_div_iff₀ (pow_pos h 2) h,sq (unit:ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl h.le
  · rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg (by exact_mod_cast (show 0 ≤ root a+1 by omega)) h.le,?_⟩
    rw [real,real,div_pow,div_le_div_iff₀ h (pow_pos h 2),sq (unit:ℝ),
      ← mul_assoc,Int.cast_add,Int.cast_one]
    exact mul_le_mul_of_nonneg_right hr.le h.le

namespace Interval

def sqrt0 (X : Interval) : Interval := ⟨root (max 0 X.a),root X.b + 1⟩

variable {x : ℝ} {X : Interval}

theorem Holds.sqrt0 (h : X.Holds x) (hx : 0 ≤ x) :
    X.sqrt0.Holds (Real.sqrt x) := by
  have k : 0 ≤ X.b := by
    have m := (le_div_iff₀ unit_cast).mp (hx.trans h.2)
    rw [zero_mul] at m
    exact_mod_cast m
  have l : real (max 0 X.a) ≤ x := by
    rcases le_total 0 X.a with e|e
    · rw [max_eq_right e]
      exact h.1
    · rw [max_eq_left e]
      simpa [real] using hx
  exact ⟨(root_ok (le_max_left 0 X.a)).1.trans (Real.sqrt_le_sqrt l),
    (Real.sqrt_le_sqrt h.2).trans (root_ok k).2⟩

end Interval
end Chart.Fixed
end
end N18.Interpolation.LabelLaw.Ball
