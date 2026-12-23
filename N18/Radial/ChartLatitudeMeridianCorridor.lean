import N18.Radial.ChartLatitudeDawn

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Corridor
open Mesh Area


theorem selected {a b i j : ℕ} (h : Latitude.Dawn.Done a b i j) : Done a b i j := by
  intro p t E hp hq ht hr hu he
  exact h hp hq.2 ht hr hu he

theorem rad_mono {a b : ℕ} (h : a ≤ b) : rad a ≤ rad b := by
  unfold rad
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem restrict {a b i j : ℕ} (x y l r : ℕ) (h : Done a b i j)
    (u : a ≤ x ∧ y ≤ b ∧ i ≤ l ∧ r ≤ j ∧ y < 1000000) : Done x y l r := by
  intro p t E hp hq ht hr hu he
  obtain ⟨ha,hb,hi,hj,hy⟩ := u
  have t₁ := (rad_mono ha).trans hr.1.1
  have t₂ := lt_of_lt_of_le (hr.2.resolve_right hy.ne) (rad_mono hb)
  exact h hp hq ht ⟨⟨t₁,t₂.le⟩,Or.inl t₂⟩
    ⟨(rad_mono hi).trans hu.1,hu.2.trans (rad_mono hj)⟩ he


end Chart.First.Inland.Corridor
end
end N18.Interpolation.LabelLaw.Ball
