import N18.Radial.ChartTinyArchFjordPlot

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

variable {g : Base} {T : Tilt} {q l u : ℚ} {B : Panel}

theorem top_gt (d : Dilation g T q) (h₀ : 0 ≤ l) (hl : l < u) :
    l < Fjord.stretch g * u :=
  hl.trans_le (le_mul_of_one_le_left (h₀.trans hl.le) (d.one.trans d.top))

theorem larger (d : Dilation g T q) (h₀ : 0 ≤ l) (hl : l < u)
    {x : Table} (hx : x ∈ (panel T B (q*l) (q*u)).cut 1) :
    x ∈ (panel T B l (Fjord.stretch g*u)).cut 1 := by
  have h₁ : l ≤ q*l := le_mul_of_one_le_left h₀ d.one
  have h₂ : q*u ≤ Fjord.stretch g*u := mul_le_mul_of_nonneg_right d.top (h₀.trans hl.le)
  have ht := hx.2.1
  change 0 < ((B.strip T).y x.1.1 - ↑(q*l))/(↑(q*u)-↑(q*l)) at ht
  have hw : (0:ℝ) < ↑(q*u) - ↑(q*l) :=
    sub_pos.mpr (Rat.cast_lt.mpr (mul_lt_mul_of_pos_left hl d.pos))
  have hv := (lt_div_iff₀ hw).mp ht
  rw [zero_mul] at hv
  have hx' := (Rat.cast_le.mpr h₁).trans_lt (sub_pos.mp hv)
  exact panel_mem (top_gt d h₀ hl)
    ⟨hx.1.1.1,⟨hx'.le,hx.1.1.2.1.2.trans (Rat.cast_le.mpr h₂)⟩,hx.1.1.2.2⟩ hx.1.2 hx'

theorem fee_scaled (d : Dilation g T q) {J M : ℝ}
    (h : J*((u:ℝ)-l) ≤ M) :
    J*((↑(q*u):ℝ)-↑(q*l)) ≤ q*M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Rat.cast_nonneg.mpr d.pos.le))
  push_cast
  exact le_of_eq (by ring)

theorem fee_top (d : Dilation g T q) {J M : ℝ}
    (hm : 0 ≤ M)
    (h : J*(↑(Fjord.stretch g*(u-l)):ℝ) ≤ M) :
    J*((↑(q*u):ℝ)-↑(q*l)) ≤ M := by
  have hv : (0:ℝ) ≤ q := Rat.cast_nonneg.mpr d.pos.le
  have hw : (q:ℝ) ≤ Fjord.stretch g := Rat.cast_le.mpr d.top
  push_cast at h ⊢
  by_cases hn : 0 ≤ J*((u:ℝ)-l)
  · linarith only [h,mul_le_mul_of_nonneg_right hw hn]
  linarith only [hm,mul_nonpos_of_nonneg_of_nonpos hv (le_of_not_ge hn)]

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
