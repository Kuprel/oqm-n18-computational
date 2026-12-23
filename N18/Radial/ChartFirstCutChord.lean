import N18.Radial.ChartFirstCuts
import N18.Radial.ChartLatitudeFastDesk
import N18.Radial.MosaicPath

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Slices
open Mesh Fixed Fast.Refine.Cuts

def Within (k n : ℕ) (y : ℝ) := y ∈ Icc ((k:ℝ)/n) (((k+1:ℕ):ℝ)/n)

theorem cover {n : ℕ} {y : ℝ} (h : 0 < n) (hy : y ∈ Icc (0:ℝ) 1) :
    ∃ k < n, Within k n y := by
  have e : 0 < (n:ℝ) := by exact_mod_cast h
  apply Mosaic.between_edges (f:=fun k => (k:ℝ)/n) h
  simpa [e.ne'] using hy

theorem chord_ok (x y : ℤ) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    real (chord k n x y) ≤ blend ((k:ℝ)/n) (real x) (real y) := by
  have ne : (n:ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have nr : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : real ((n:ℤ) * chord k n x y) ≤ real ((n:ℤ) * x + k * (y - x)) := by
    apply real_le
    rw [mul_comm]
    exact Int.ediv_mul_le _ ne
  rw [real_scale,real_add,real_scale,real_scale,real_sub] at h
  push_cast at h
  apply le_of_mul_le_mul_left _ nr
  exact h.trans_eq (by unfold blend; field_simp; ring)

theorem segment_ok (x z : ℤ) {k n : ℕ} {y : ℝ} (hn : 0 < n) (hy : Within k n y) :
    real (Fast.Refine.Cuts.segment k n x z) ≤ blend y (real x) (real z) := by
  unfold Fast.Refine.Cuts.segment
  split
  · next e =>
    apply (chord_ok x z k hn).trans
    unfold blend
    linarith only [mul_le_mul_of_nonneg_right hy.1 (sub_nonneg.mpr (real_le e))]
  · next e =>
    apply (chord_ok x z (k+1) hn).trans
    unfold blend
    linarith only [mul_le_mul_of_nonneg_right hy.2 (sub_nonneg.mpr (real_le (le_of_not_ge e)))]

theorem floor_ok (f : Box.Pair → ℤ) {k n : ℕ} {x y : ℝ}
    (hn : 0 < n) (hy : Within k n y) (hx : x ∈ Icc (0:ℝ) 1) :
    real (floorAt k n f) ≤ bilinear x y
      (real (f (false,false))) (real (f (false,true)))
      (real (f (true,false))) (real (f (true,true))) := by
  unfold floorAt bilinear
  rw [← blend_repeat x (real _)]
  exact blend_mono hx ((real_le (min_le_left _ _)).trans (segment_ok _ _ hn hy))
    ((real_le (min_le_right _ _)).trans (segment_ok _ _ hn hy))

end Chart.First.Slices
end
end N18.Interpolation.LabelLaw.Ball
