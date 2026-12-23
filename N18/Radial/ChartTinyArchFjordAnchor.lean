import N18.Radial.ChartTinyArchShoreRows
import N18.Radial.ChartTinyDeltaFjord

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open Fixed Fixed.Interval

structure Dilation (g : Base) (T : Tilt) (q : ℚ) : Prop where
  one : 1 ≤ q
  top : q ≤ Fjord.stretch g
  anchor : (Fjord.anchor g).interval.Holds (T.c/q)
  lower : (q:ℝ)*basic g ≤ T.c

variable {g : Base} {T : Tilt} {q : ℚ}

theorem Dilation.pos (u : Dilation g T q) : 0 < q := lt_of_lt_of_le zero_lt_one u.one

theorem choose_ratio (h : Setup g T) (hp : 0 < basic g) : ∃ q, Dilation g T q := by
  have hb : (basic g:ℝ) = real g.c.a := by
    rw [basic,max_eq_right (by have h := lt_max_iff.mp hp; exact (h.resolve_left (lt_irrefl _)).le),rat_eq]
  have hm : 0 < real g.c.a := hb ▸ Rat.cast_pos.mpr hp
  have hc : real g.c.a ≤ T.c := h.1.1
  have hu : T.c ≤ real g.c.b := h.1.2
  have hr : real g.c.a < real (g.c.a + 1) := by
    rw [real_add]
    exact lt_add_of_pos_right _ (div_pos (by norm_num) unit_cast)
  rcases hc.eq_or_lt with hc|hc
  · refine ⟨1,le_rfl,le_max_left _ _,?_,?_⟩
    · rw [Fjord.anchor,Fast.Word.pack_ok,Rat.cast_one,div_one,← hc]
      exact ⟨le_rfl,hr.le⟩
    rw [Rat.cast_one,one_mul,hb,hc]
  have hq : max 1 (T.c / real (g.c.a+1)) < T.c / real g.c.a :=
    max_lt ((one_lt_div hm).mpr hc) (div_lt_div_of_pos_left (hm.trans hc) hm hr)
  obtain ⟨q,hl,hq⟩ := exists_rat_btwn hq
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hl
  have h₀ := zero_lt_one.trans h₁
  have ha := (lt_div_iff₀ hm).mp hq
  refine ⟨q,by exact_mod_cast h₁.le,?_,?_,?_⟩
  · refine le_max_of_le_right ?_
    have hv : (q:ℝ) ≤ ((rat g.c.b / basic g : ℚ):ℝ) := by
      rw [Rat.cast_div,rat_eq,hb]
      exact hq.le.trans (div_le_div_of_nonneg_right hu hm.le)
    exact Rat.cast_le.mp hv
  · rw [Fjord.anchor,Fast.Word.pack_ok]
    exact ⟨(le_div_iff₀ h₀).mpr ((mul_comm ..).trans_le ha.le),
      (div_le_iff₀ h₀).mpr (((div_lt_iff₀ (hm.trans hr)).mp h₂).le.trans_eq (mul_comm ..))⟩
  rw [hb]
  exact ha.le

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
