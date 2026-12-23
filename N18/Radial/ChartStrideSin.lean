import N18.Radial.ChartStride

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


open Chart.Lattice
open Mesh (rad)


def stepSin (m n : ℕ) :=
  let x := Pay.ratio m
  let y := Pay.ratio n
  (y.mul x.normal).sub (y.normal.mul x)

theorem angle_sin {m : ℕ} (h : m ≤ 1000000) :
    sin (Chart.Series.angle m) = rad m := by
  have hu : (m:ℝ) ≤ 1000000 := by exact_mod_cast h
  apply Real.sin_arcsin
  · have : 0 ≤ rad m := by unfold rad; positivity
    linarith only [this]
  · unfold rad
    linarith only [hu]

theorem stepSin_ok {m n : ℕ} (hm : m ≤ 1000000) (hn : n ≤ 1000000) :
    (stepSin m n).Holds (sin (Chart.Series.angle n-Chart.Series.angle m)) := by
  have a : |rad m| ≤ 1 := (angle_sin hm) ▸ Real.abs_sin_le_one (Chart.Series.angle m)
  have b : |rad n| ≤ 1 := (angle_sin hn) ▸ Real.abs_sin_le_one (Chart.Series.angle n)
  rw [Real.sin_sub,angle_sin hm,angle_sin hn,Chart.Series.angle,Chart.Series.angle,
    Real.cos_arcsin,Real.cos_arcsin]
  exact ((Pay.ratio_ok n).mul ((Pay.ratio_ok m).normal a)).sub
    (((Pay.ratio_ok n).normal b).mul (Pay.ratio_ok m))

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
