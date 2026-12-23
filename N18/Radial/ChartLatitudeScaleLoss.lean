import N18.Radial.ChartLatitudeScaleGood

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Vary
open Pole N18.Radial.TinyNative.Delta


open N18.Radial.TinyNative.Delta.Vary

def early (T : Tilt) (m : ℚ) (g : Base) (B : Panel) (l u : ℚ) :=
  piece T B l u ∩ B.sector.area T l ((l:ℝ)+shift T m g B l u)

theorem early_other {T : Tilt} {m : ℚ} {g : Base} {B : Panel} {l u : ℚ} {x : Table}
    (hx : x ∈ early T m g B l u) : ¬primary x := by
  refine B.sector.other _ hx.1.1 ?_
  intro he
  have h := hx.2.2.1.2
  rw [shift,N18.Radial.TinyNative.Delta.Vary.length,if_pos ((north_iff B).mpr he),
    Rat.cast_zero,mul_zero,add_zero] at h
  exact (piece_lt hx.1).not_ge h

theorem early_bound {T : Tilt} {m : ℚ} {g : Base} {B : Panel} {l u : ℚ}
    (h : Setup g T) (hb : B.good) (hl : l < u) (i : Axis) :
    Major (regular (early T m g B l u)) (Cap.mid i)
      (T.c * ((part m Native.table g (directions B) l u).mass i:ℝ)) := by
  let a := shift T m g B l u
  let f := min 1 (a / ((u:ℝ)-l))
  have hv : 0 < (u:ℝ)-l := sub_pos.mpr (Rat.cast_lt.mpr hl)
  have hm : (0:ℝ) ≤ (meters g B l u).cap i := Rat.cast_nonneg.mpr (meter_nn ..)
  have e : T.c * ((part m Native.table g (directions B) l u).mass i:ℝ) =
      ((meters g B l u).cap i:ℝ) * (a / ((u:ℝ)-l)) := by
    rw [mass_eq]
    simp only [part,a,shift,meters,Rat.cast_div,Rat.cast_sub]
    ring
  rw [e]
  have hs : regular (early T m g B l u) ⊆ (panel T B l u).cut f := by
    intro x hx
    have v := piece_sub hl (show x ∈ regular (piece T B l u) from ⟨hx.1.1,hx.2⟩)
    exact ⟨v.1,v.2.1,le_min v.2.2 ((div_le_iff₀ hv).mpr (by
      rw [div_mul_cancel₀ _ hv.ne']
      exact sub_le_iff_le_add'.mpr hx.1.2.2.1.2))⟩
  rcases lt_or_ge 0 f with hf|hf
  · refine ((layer h hb hl i (show f ∈ Ioc 0 1 from ⟨hf,min_le_left ..⟩)
      (F := Cap.mid i) (P := 1) (Q := 0) le_rfl (by simp)).restrict hs).widen ?_
    have hu := mul_le_mul_of_nonneg_left (show f ≤ a / ((u:ℝ)-l) from min_le_right ..) hm
    norm_num [gain]
    linarith only [hu]
  exact (Major.none (fun x hx => ((hs hx).2.1.not_ge ((hs hx).2.2.trans hf)).elim)).widen
    (mul_nonneg hm (div_nonneg (shift_nn ..) hv.le))

end Arch.Vary

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
