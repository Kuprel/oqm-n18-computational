import N18.Radial.ChartTinyArchVaneRetained
import N18.Radial.ChartTinyDeltaWind

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed
open Pole.Native Cap.FastCheck

def rawAt (ps : List Patch) (l u : ℚ) : Cells :=
  (TinyNative.Delta.Directed.raw Pole.Native.table
    (lowPairs.map (Pole.Native.entry true)) (ps.map (Pole.Native.entry false)) l u).read

theorem edge_bound (ps : List Patch) (l u : ℚ) (i j : Axis) :
    max ((1-(l:ℝ))*Bank.both 0 ps i j + l*Bank.both 1 ps i j)
      ((1-(u:ℝ))*Bank.both 0 ps i j + u*Bank.both 1 ps i j) =
        actual (rawAt ps l u) i j := by
  rw [actual,rawAt,TinyNative.Delta.Directed.raw,Pole.Native.stash_eq,← Pole.Native.patches,
    ← Pole.Native.patches]
  simp only [Pole.Native.matrix_cached,Pole.Native.matrix_eq]
  simp only [TinyNative.Delta.Directed.rawClip,
    TinyNative.Index.read,Pole.Native.get_eq,TinyNative.Cap.peak,TinyNative.Cap.chord,
    Rat.cast_max,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,base_ok ps i j,top_ok ps i j]

theorem bound_ok (ps : List Patch) {l u : ℚ} {r : ℝ} (hr : r ∈ Icc (l:ℝ) u)
    (i j : Axis) : Bank.both r ps i j ≤ actual (rawAt ps l u) i j := by
  rw [← edge_bound]
  have e : Bank.both r ps i j =
      (1-r)*Bank.both 0 ps i j+r*Bank.both 1 ps i j := by
    unfold Bank.both Bank.rule blend
    ring
  rw [e]
  rcases le_total (Bank.both 0 ps i j) (Bank.both 1 ps i j) with h|h
  · refine le_max_of_le_right ?_
    linarith only [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr h)]
  refine le_max_of_le_left ?_
  linarith only [mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr h)]

end Directed
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
