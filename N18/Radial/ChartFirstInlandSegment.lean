import N18.Radial.ChartFirstInlandPair

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Endpoint
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta

open Tiny.Cap.FastCheck
open N18.Radial.TinyNative.Cap (peak)
open Tiny.Pole.Native

theorem endpoint_le (ps : List Patch) {l u r : ℚ} (e : r = l ∨ r = u) (i j : Axis) :
    actual (board ps r r) i j ≤ actual (board ps l u) i j := by
  have hl (X Y : Cells) (k : Axis) : peak X Y r r i k ≤ peak X Y l u i k := by
    rcases e with rfl|rfl
    · simpa only [peak,max_self] using (le_max_left
        (TinyNative.Cap.chord r (X i k) (Y i k)) (TinyNative.Cap.chord u (X i k) (Y i k)))
    · simpa only [peak,max_self] using (le_max_right
        (TinyNative.Cap.chord l (X i k) (Y i k)) (TinyNative.Cap.chord r (X i k) (Y i k)))
  refine Rat.cast_le.mpr ?_
  simp only [board,TinyNative.Cap.board,TinyNative.Cap.clip,TinyNative.Index.read,Tiny.Pole.Native.get_eq]
  exact max_le_max (hl _ _ _) (hl _ _ _)

theorem segment {l r u x y z : ℝ} (h : r ∈ Icc l u)
    (a : blend l x y ≤ z) (b : blend u x y ≤ z) : blend r x y ≤ z := by
  unfold blend at *
  rcases le_total x y with g|g
  · linarith only [b,mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr g)]
  · linarith only [a,mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr g)]

theorem between {l r u : ℝ} {ps : List Patch} {d : Table → ℝ} {E : Set Frame}
    (h : r ∈ Icc l u) (a : meets l ps d E) (b : meets u ps d E) :
    meets r ps d E :=
  fun A ha he => segment h (a A ha he) (b A ha he)

end Chart.First.Inland.Endpoint
end
end N18.Interpolation.LabelLaw.Ball
