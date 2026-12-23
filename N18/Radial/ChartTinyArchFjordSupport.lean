import N18.Radial.ChartTinyArchFjordCredit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

theorem cash_le {q v z₀ z₁ : ℚ} (h₁ : 1 ≤ v) (ht : v ≤ q) {z : ℝ}
    (hn : 0 ≤ z) (hz : z ∈ Icc (z₀:ℝ) z₁) (a b : ℚ) (y : ℝ) :
    beam (Beam.boundary a (Fjord.cash q b) z₀ z₁) y ≤ (a:ℝ)*y+b*((v:ℝ)*z) := by
  refine (boundary_le _ _ hz y).trans ?_
  rw [← mul_assoc (b:ℝ)]
  rw [← Rat.cast_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr ?_) hn)
  rw [Fjord.cash]
  rcases le_total 0 b with h|h
  · exact (min_le_left ..).trans (le_mul_of_one_le_right h h₁)
  exact (min_le_right ..).trans ((mul_comm ..).trans_le (mul_le_mul_of_nonpos_left ht h))

theorem northern {a b c D z₀ z₁ q v : ℚ} {C z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h₀ : 1 ≤ v) (ht : v ≤ q) (hc : (v:ℝ)*c ≤ C)
    (hn : 0 ≤ z) (hz : z ∈ Icc (z₀:ℝ) z₁) (l u : ℚ) (y : ℝ) :
    beam (Fjord.north l u z₀ z₁ q c a b D) y ≤ ramps a b (C*z) y - D*((v:ℝ)*z) := by
  let h := min a b
  have hh : (0:ℝ) ≤ h := Rat.cast_nonneg.mpr (le_min ha hb)
  have h₁ : (h:ℝ) ≤ b := Rat.cast_le.mpr (min_le_right _ _)
  have hz' : (c:ℝ)*((v:ℝ)*z) ≤ C*z := by
    rw [← mul_assoc,mul_comm (c:ℝ)]
    exact mul_le_mul_of_nonneg_right hc hn
  refine le_trans (b := (a:ℝ)*(y+c*((v:ℝ)*z))+h*max 0 (c*((v:ℝ)*z)-y)-D*((v:ℝ)*z)) ?_ ?_
  · have h₀ : beam ((Beam.boundary a (Fjord.cash q (a*c-D)) z₀ z₁).best
        (Beam.boundary (a-h) (Fjord.cash q ((a+h)*c-D)) z₀ z₁) l u) y ≤
        (a:ℝ)*(y+c*((v:ℝ)*z))+h*max 0 (c*((v:ℝ)*z)-y)-D*((v:ℝ)*z) := by
      apply best_le
      · refine (cash_le h₀ ht hn hz _ _ y).trans ?_
        push_cast
        linarith only [mul_nonneg hh (le_max_left 0 ((c:ℝ)*((v:ℝ)*z)-y))]
      refine (cash_le h₀ ht hn hz _ _ y).trans ?_
      push_cast
      linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 ((c:ℝ)*((v:ℝ)*z)-y)) hh]
    rw [Fjord.north]
    split
    · next hq =>
      refine best_le _ _ _ h₀ ?_
      simp only [beam,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
        Rat.cast_zero,add_zero]
      exact support_le (by exact_mod_cast hq.1) (by exact_mod_cast hq.2.1)
        (by exact_mod_cast hq.2.2)
    exact h₀
  refine sub_le_sub_right (add_le_add ?_ ?_) _
  · exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl hz').trans (le_max_right _ _))
      (by exact_mod_cast ha)
  exact mul_le_mul h₁ (max_le_max le_rfl (sub_le_sub_right hz' y)) (le_max_left ..)
    (by exact_mod_cast hb)

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
