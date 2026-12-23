import N18.Radial.ChartTinyArchOrbitEdge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Orbit
open Pole Finset 


open Pole.Native Cap.FastCheck

def kernelAt (ps : List Patch) (l u : ℚ) : Cells :=
  (TinyNative.Delta.Orbit.board Pole.Native.table
    (lowPairs.map (Pole.Native.entry true)) (ps.map (Pole.Native.entry false)) l u).read

theorem diff_eq (x y : ℝ) : max (x-y) (y-x) = |x-y| := by
  rw [abs_eq_max_neg,neg_sub]

theorem aff (s : ℝ) (ps : List Patch) (i j : Axis) :
    Bank.both s ps i j = blend s (Bank.both 0 ps i j) (Bank.both 1 ps i j) := by
  unfold Bank.both Bank.rule blend
  ring

theorem value_eq (ps : List Patch) (r : ℚ) (i j : Axis) :
    (TinyNative.Delta.Orbit.value (kernel true lowPairs) (kernel false ps) r i j : ℝ) =
      averaged (Bank.both r ps) i j := by
  rw [averaged,aff r ps,aff r ps]
  simp only [TinyNative.Delta.Orbit.value,TinyNative.Delta.Orbit.adjust,
    TinyNative.Delta.Orbit.share,TinyNative.Cap.chord,Rat.cast_max,Rat.cast_add,Rat.cast_mul,
    Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,
    base_ok ps _ _,top_ok ps _ _,diff_eq,share,adjust,blend]

theorem edge (ps : List Patch) (l u : ℚ) (i j : Axis) :
    max (averaged (Bank.both l ps) i j) (averaged (Bank.both u ps) i j) =
      actual (kernelAt ps l u) i j := by
  rw [← value_eq,← value_eq,actual,kernelAt,TinyNative.Delta.Orbit.board,
    Pole.Native.stash_eq,← Pole.Native.patches,← Pole.Native.patches]
  simp only [Pole.Native.matrix_cached,Pole.Native.matrix_eq]
  simp only [TinyNative.Delta.Orbit.clip,TinyNative.Index.read,Pole.Native.get_eq,Rat.cast_max]

theorem bound_ok (ps : List Patch) {l u : ℚ} {r : ℝ} (hr : r ∈ Icc (l:ℝ) u)
    (i j : Axis) : averaged (Bank.both r ps) i j ≤ actual (kernelAt ps l u) i j := by
  have h := (edge ps l u i j).le
  unfold averaged at h ⊢
  rw [aff r ps,aff r ps]
  rw [aff l ps,aff l ps,aff u ps,aff u ps] at h
  exact adjust_upper hr i.2.2 j.2.2 (max_le_iff.mp h).1 (max_le_iff.mp h).2

end Arch.Orbit


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
