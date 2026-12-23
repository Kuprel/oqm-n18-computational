import N18.Radial.ChartMidDispatchPatchCompute

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Slices.Patch

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Mesh Fast.Refine Chart.Series

theorem round_up (p n : ℕ) (hn : 0 < n) :
    p ≤ ((p + (n-1))/n) * n := by
  have a := Nat.div_add_mod (p+(n-1)) n
  have b := Nat.mod_lt (p+(n-1)) hn
  rw [Nat.mul_comm] at a
  omega

def market (b : Chart.Series.Side) (j n : ℕ) : Chart.Series.Side :=
  (Turn.start b.1 b.2 j n,Turn.finish b.1 b.2 j n)

theorem market_ok {b : Chart.Series.Side} {j n : ℕ} {x : ℝ}
    (hb : rad b.1 ≤ rad b.2) (hn : 0 < n) (h : Slices.Within j n x) :
    blend x (rad b.1) (rad b.2) ∈ Icc (rad (market b j n).1) (rad (market b j n).2) := by
  have e : (b.1:ℝ) ≤ b.2 := by unfold rad at hb; linarith only [hb]
  have u : b.1 ≤ b.2 := by exact_mod_cast e
  have nr : 0 < (n:ℝ) := by exact_mod_cast hn
  have p := Nat.div_mul_le_self ((b.2-b.1)*j) n
  have q := round_up ((b.2-b.1)*(j+1)) n hn
  have lo : ((((b.2-b.1)*j/n:ℕ):ℝ)) ≤ (b.2-(b.1:ℝ))*((j:ℝ)/n) := by
    rw [← mul_div_assoc,le_div_iff₀ nr,← Nat.cast_sub u]
    exact_mod_cast p
  have hi : (b.2-(b.1:ℝ))*(((j+1:ℕ):ℝ)/n) ≤
      (((b.2-b.1)*(j+1)+(n-1))/n:ℕ) := by
    rw [← mul_div_assoc,div_le_iff₀ nr,← Nat.cast_sub u]
    exact_mod_cast q
  have l := lo.trans (mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr e))
  have r := (mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr e)).trans hi
  simp only [mem_Icc,market,Turn.start,Turn.finish,blend,rad,Nat.cast_add]
  constructor <;> linarith only [l,r]

end Chart.First.Slices.Patch
end
end N18.Interpolation.LabelLaw.Ball
