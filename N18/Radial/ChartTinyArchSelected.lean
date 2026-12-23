import N18.Radial.ChartTinyArchCut

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Fleet
open TinyNative.Delta.Quick

variable {S : Region} {d : Table → ℝ} {b : Clip} {p : Prices}

theorem frac_pos (g : S.Good d b.decode) : 0 < b.f :=
  rat_strict.lt_iff_lt.mp (rat_zero.trans_lt g.frac.1)

theorem selected (g : S.Good d b.decode) (h : CorrectClip b)
    {x : Table} (hx : x ∈ S.cut b.decode.frac) (ht : d x ≤ bill mark (vector (labels p)) x) :
    x ∈ S.cut (rat (b.cut p)) := by
  have hv := Region.incl g.frac'.2 hx
  have hm := (g.ask x hv).trans (ht.trans ((g.price _ x hv).trans (Rat.cast_le.mpr (h.bound p))))
  have h₁ : rat b.l ≤ b.decode.low := by rw [h.low]; exact down_le _
  have h₂ : rat b.u ≤ b.decode.high := by rw [h.high]; exact down_le _
  have hy : S.param x ∈ Icc 0 1 := ⟨hv.2.1.le,hv.2.2⟩
  have he := (line_pos (Rat.cast_le.mpr h₁) (Rat.cast_le.mpr (h₁.trans g.high)) hy).trans hm
  refine ⟨hx.1,hx.2.1,cut_ok hx.2 (rat_strict.le_iff_le.mp (Rat.cast_le.mp he)) ?_⟩
  exact (line_le hy (Rat.cast_le.mpr h₁) (Rat.cast_le.mpr h₂)).trans hm

theorem selected_good (g : S.Good d b.decode) (h : 0 < b.cut p) :
    S.Good d ({b with f := b.cut p}:Clip).decode :=
  ⟨g.low,g.high,⟨rat_zero.symm.trans_lt (rat_strict h),
    (rat_mono (cut_le _ _ _ (frac_pos g).le)).trans g.frac.2⟩,g.cap,g.ask,g.price,g.lift⟩

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
