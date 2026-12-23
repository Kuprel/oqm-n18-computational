import N18.Radial.ChartTinyArchVertexReturn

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

theorem clean {l h a b : ℤ} (h₀ : 0 ≤ Rank.bound l h a b) :
    0 ≤ a ∧ (0 < b → l ≤ 0 → 0 < a) := by
  have u : 0 ≤ a := by
    by_contra! e
    rw [Rank.bound,if_pos e] at h₀
    omega
  refine ⟨u,fun hb hl => ?_⟩
  by_contra! e
  obtain rfl : a = 0 := by omega
  have v : ¬(0 < h ∧ b*h ≤ 0) := fun z => (mul_pos hb z.1).not_ge z.2
  simp [Rank.bound,not_le.mpr hb,not_lt.mpr hl,v] at h₀

theorem dominated {l h a b A B r : ℤ}
    (ord : 0 < h → l ≤ h) (above : a ≤ A) (below : B ≤ b)
    (ok : 0 ≤ Rank.bound l h a b) (cost : Rank.bound l h a b ≤ r) :
    0 ≤ Rank.bound l h A B ∧ Rank.bound l h A B ≤ r := by
  obtain ⟨ha,special⟩ := clean ok
  refine certified ord (ha.trans above) (ok.trans cost)
    (fun g e => (special (g.trans_le below) e).trans_le above) ?_
  intro t ht hl hh
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (by exact_mod_cast below) ht)
    (by exact_mod_cast above)) (within ok cost ht hl hh)

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
