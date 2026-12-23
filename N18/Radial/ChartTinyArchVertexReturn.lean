import N18.Radial.ChartTinyArchVertexCeiling

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Column
open TinyNative.Delta.Rank

set_option maxHeartbeats 250000

theorem certified {l h a b r : ℤ}
    (ord : 0 < h → l ≤ h) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (special : 0 < b → l ≤ 0 → 0 < a)
    (H : ∀ t : ℝ, 0 ≤ t → (l:ℝ) ≤ t → (0 < h → t ≤ (h:ℝ)) →
      (b:ℝ)*t - a ≤ ((r:ℝ)*TinyNative.Delta.scale^2)*t^2) :
    0 ≤ Rank.bound l h a b ∧ Rank.bound l h a b ≤ r := by
  unfold Rank.bound
  rw [if_neg (not_lt.mpr ha)]
  by_cases hb : b ≤ 0
  · rw [if_pos hb]; exact ⟨le_rfl,hr⟩
  rw [if_neg hb]
  have hb' := lt_of_not_ge hb
  have bp : (0:ℝ) < b := by exact_mod_cast hb'
  split
  · next v =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at v
    exact at_end v.1 hr (H l (by exact_mod_cast v.1.le) le_rfl (fun h => by exact_mod_cast ord h))
  rename_i vl
  split
  · next v =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at v
    exact at_end v.1 hr (H h (by exact_mod_cast v.1.le) (by exact_mod_cast ord v.1) (fun _ => le_rfl))
  rename_i vh
  simp only [Bool.and_eq_true,decide_eq_true_eq,not_and,not_le] at vl vh
  have bl : b*l ≤ 2*a := by
    rcases le_or_gt l 0 with e|e
    · exact (mul_nonpos_of_nonneg_of_nonpos hb'.le e).trans (by omega)
    exact (vl e).le
  have ap : 0 < a := by
    rcases le_or_gt l 0 with e|e
    · exact special hb' e
    have := mul_pos hb' e
    omega
  rw [if_pos ap]
  apply at_critical ap hb'
  apply H _ (by positivity)
  · apply (le_div_iff₀ bp).mpr
    rw [mul_comm]
    exact_mod_cast bl
  intro e
  apply (div_le_iff₀ bp).mpr
  rw [mul_comm (h:ℝ)]
  exact_mod_cast (vh e).le

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
