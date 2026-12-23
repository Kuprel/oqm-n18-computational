import N18.Radial.ChartTinyArchAmounts

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


def panel (T : Tilt) (B : Panel) (l u : ℚ) : Region :=
  ⟨{x ∈ B.sector.area T l u | Interior x.1.1},
    fun x => ((B.strip T).y x.1.1-l)/((u:ℝ)-l)⟩

theorem panel_mem {T : Tilt} {B : Panel} {l u : ℚ} (h : l < u) {x : Table}
    (hx : x ∈ B.sector.area T l u) (hR : Interior x.1.1)
    (h' : (l:ℝ) < (B.strip T).y x.1.1) : x ∈ (panel T B l u).cut 1 :=
  ⟨⟨hx,hR⟩,div_pos (sub_pos.mpr h') (sub_pos.mpr (Rat.cast_lt.mpr h)),
    (div_le_one (sub_pos.mpr (Rat.cast_lt.mpr h))).mpr (sub_le_sub_right hx.2.1.2 _)⟩

theorem gain_scale {L : ℝ} (hL : 0 < L) (P Q f : ℝ) :
    gain P (Q/L) (L*f) = L*gain P Q f := by
  unfold gain
  by_cases e : Q = 0
  · rw [e,zero_div,if_pos rfl,if_pos rfl]
    ring
  rw [if_neg e,if_neg (div_ne_zero e hL.ne'),← mul_assoc,div_mul_cancel₀ _ hL.ne']
  rw [div_div_eq_mul_div]
  ring

theorem panel_lift {T : Tilt} {B : Panel} {l u : ℚ} (h : l < u)
    {e : Envelope} (i : Axis) {f : ℝ} (hf : f ∈ Ioc 0 1)
    {F : Table → ℝ} {P Q : ℝ} (hQ : 0 ≤ Q)
    (hF : ∀ x ∈ (panel T B l u).cut f, F x ≤ Cap.mid i x *
      max 0 (P-Q*(panel T B l u).param x))
    (J : ℝ → ℝ) (hJ : Continuous J) (hn : ∀ y, 0 ≤ J y) {H : ℝ} (hH : 0 ≤ H)
    (hc : ∀ x ∈ (panel T B l u).cut 1,
      Cap.mid i x ≤ H * J ((B.strip T).angle x.1.1))
    (ht : H * (((∫ y in Icc B.sector.α B.sector.β, J y ∂unitLaw) / T.k) *
      ((u:ℝ)-l)) ≤ e.cap i) :
    Major ((panel T B l u).cut f) F ((e.cap i:ℝ)*gain P Q f/2) := by
  let L := (u:ℝ)-l
  let I := ∫ y in Icc B.sector.α B.sector.β, J y ∂unitLaw
  have hL : 0 < L := sub_pos.mpr (Rat.cast_lt.mpr h)
  refine Major.widen (weighted B.ring.C.straight B.ring.b (B.strip T)
    (l := l) (u := (l:ℝ)+L*f) (P := P) (Q := Q/L)
    (le_add_of_nonneg_right (mul_nonneg hL.le hf.1.le)) hH (div_nonneg hQ hL.le)
    hJ hn (M := I/T.k) le_rfl ?_) ?_
  · intro x hx
    have hp := hx.1.1
    have hu : ((B.strip T).y x.1.1 - (l:ℝ)) / L ≤ f := hx.2.2
    refine ⟨x.1.1,⟨⟨hp.2.1.1,?_⟩,hp.2.2⟩,B.sector.tag_eq _ hp,?_⟩
    · linarith only [(div_le_iff₀ hL).mp hu]
    refine (hF _ hx).trans ?_
    have hm : (panel T B l u).param x = ((B.strip T).y x.1.1-l)/L := rfl
    rw [hm,← mul_div_assoc,div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (hc x (Region.incl hf.2 hx)) (le_max_left _ _)
  rw [add_sub_cancel_left,gain_scale hL]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [← mul_assoc, mul_assoc H]
  exact mul_le_mul_of_nonneg_right ht (gain_nn hQ hf.1.le)

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
