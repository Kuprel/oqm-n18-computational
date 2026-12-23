import N18.Radial.ChartTinyArchStartCheck

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Starter

theorem paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200)
    (ht : t ∈ Icc (0:ℝ) 1) (hp' : 267/500 ≤ p)
    (hl : 999997/1000000 ≤ t) (hu : t ≤ 1999999/2000000)
    {E : Set Frame} (he : Shape E) : Bridge.paid hp hq ht E := by
  refine Range.paid hp hq ht (v := start) (P := road 3 36) (n := 18)
    (m := 1) (z := warm) checked ?_ ?_ ?_ he
  · norm_num [start,bias]
    constructor <;> linarith only [hp',hq]
  · norm_num [start]
    constructor <;> linarith only [hl,hu]
  · simp only [start,true_iff]
    linarith only [hl]

end Starter

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
