import N18.Radial.ChartSeries

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Series
open Mesh Real

structure Block where
  t₀ : ℕ
  t₁ : ℕ
  c₀ : ℕ
  c₁ : ℕ
  polar : Bool
  dc : ℕ
  dt : ℕ
  ts : List ℕ
  cs : List ℕ

namespace Block
variable (B : Block)

def valid := decide (B.t₀ < B.t₁ ∧ B.t₁ ≤ 1000000 ∧ B.c₀ < B.c₁ ∧
    (if B.polar then 990000 ≤ B.t₀ else B.t₁ ≤ 990000)) &&
    tight near B.dt B.t₁ B.t₀ B.ts && tight step B.dc B.c₁ B.c₀ B.cs

def owns (c t : ℝ) :=
  t ∈ Icc (rad B.t₀) (rad B.t₁) ∧ c ∈ Icc (rad B.c₀) (rad B.c₁) ∧
    (t < rad B.t₁ ∨ B.t₁ = 1000000)

theorem rad_mono {a b : ℕ} (h : a < b) : rad a < rad b :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by norm_num)

theorem angle_lt {a b : ℕ} (h : a < b) (hb : b ≤ 1000000) : angle a < angle b := by
  have ha : 0 ≤ rad a := by unfold rad; positivity
  have hu : rad b ≤ 1 := by
    have e : (b:ℝ) ≤ 1000000 := by exact_mod_cast hb
    unfold rad
    linarith only [e]
  exact strictMonoOn_arcsin ⟨by linarith,(rad_mono h).le.trans hu⟩
    ⟨by linarith [rad_mono h],hu⟩ (rad_mono h)

variable {B} {c t : ℝ}

theorem phase (h : B.valid = true) (hi : B.owns c t) :
    B.polar = true ↔ 99/100 ≤ t := by
  obtain ⟨_,_,_,d⟩ := of_decide_eq_true ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp h).1).1
  have k : rad 990000 = 99/100 := by norm_num [rad]
  split at d
  · next hb =>
    have u : rad 990000 ≤ rad B.t₀ := div_le_div_of_nonneg_right (Nat.cast_le.mpr d) (by norm_num)
    rw [k] at u
    exact iff_of_true hb (u.trans hi.1.1)
  · next hb =>
    have u : rad B.t₁ ≤ rad 990000 := div_le_div_of_nonneg_right (Nat.cast_le.mpr d) (by norm_num)
    rw [k] at u
    exact iff_of_false hb (not_le.mpr ((hi.2.2.resolve_right (by omega)).trans_le u))

end Block
end Chart.Series
end
end N18.Interpolation.LabelLaw.Ball
