import N18.Radial.ChartTinyArchOmit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Vary
open Pole N18.Radial.TinyNative.Delta


def translated (T : Tilt) (B : Panel) (l u : ℚ) (z : ℝ) : Region :=
  ⟨(panel T B l u).points,fun x => ((B.strip T).y x.1.1-((l:ℝ)+z))/((u:ℝ)-l)⟩

theorem translated_sub {T : Tilt} {B : Panel} {l u : ℚ} (h : l < u) {z : ℝ} (hz : 0 ≤ z) :
    (translated T B l u z).cut 1 ⊆ (panel T B l u).cut 1 := by
  intro x hx
  refine panel_mem h hx.1.1 hx.1.2 ?_
  have a := (div_pos_iff_of_pos_right (sub_pos.mpr (Rat.cast_lt.mpr h))).mp hx.2.1
  exact lt_of_le_of_lt (le_add_of_nonneg_right hz) (sub_pos.mp a)

theorem translated_lift {T : Tilt} {B : Panel} {l u : ℚ} (h : l < u) {z : ℝ} (hz : 0 ≤ z)
    {e : Envelope} (i : Axis) {f : ℝ} (hf : f ∈ Ioc 0 1)
    {F : Table → ℝ} {P Q : ℝ} (hQ : 0 ≤ Q)
    (hF : ∀ x ∈ (translated T B l u z).cut f, F x ≤ Cap.mid i x *
      max 0 (P-Q*(translated T B l u z).param x))
    (J : ℝ → ℝ) (hJ : Continuous J) (hn : ∀ y, 0 ≤ J y) {H : ℝ} (hH : 0 ≤ H)
    (hc : ∀ x ∈ (panel T B l u).cut 1,
      Cap.mid i x ≤ H * J ((B.strip T).angle x.1.1))
    (ht : H * (((∫ y in Icc B.sector.α B.sector.β, J y ∂unitLaw) / T.k) *
      ((u:ℝ)-l)) ≤ e.cap i) :
    Major ((translated T B l u z).cut f) F ((e.cap i:ℝ)*gain P Q f/2) := by
  let L := (u:ℝ)-l
  let I := ∫ y in Icc B.sector.α B.sector.β, J y ∂unitLaw
  have hL : 0 < L := sub_pos.mpr (Rat.cast_lt.mpr h)
  refine Major.widen (weighted B.ring.C.straight B.ring.b (B.strip T)
    (l := (l:ℝ)+z) (u := ((l:ℝ)+z)+L*f) (P := P) (Q := Q/L)
    (le_add_of_nonneg_right (mul_nonneg hL.le hf.1.le)) hH (div_nonneg hQ hL.le)
    hJ hn (M := I/T.k) le_rfl ?_) ?_
  · intro x hx
    have hp := hx.1.1
    have hu : ((B.strip T).y x.1.1 - ((l:ℝ)+z)) / L ≤ f := hx.2.2
    refine ⟨x.1.1,⟨⟨(sub_pos.mp ((div_pos_iff_of_pos_right hL).mp hx.2.1)).le,?_⟩,hp.2.2⟩,B.sector.tag_eq _ hp,?_⟩
    · linarith only [(div_le_iff₀ hL).mp hu]
    refine (hF _ hx).trans ?_
    have hm : (translated T B l u z).param x = ((B.strip T).y x.1.1-((l:ℝ)+z))/L := rfl
    rw [hm,← mul_div_assoc,div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (hc x (translated_sub h hz (Region.incl hf.2 hx))) (le_max_left _ _)
  rw [add_sub_cancel_left,gain_scale hL]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [← mul_assoc, mul_assoc H]
  exact mul_le_mul_of_nonneg_right ht (gain_nn hQ hf.1.le)


end Arch.Vary

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
