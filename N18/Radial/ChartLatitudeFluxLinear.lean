import N18.Radial.ChartLatitudeFluxExtremes

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

open Fixed Fixed.Interval Pole

namespace Linear

def markCost (v : Axis → ℚ) (p : Vane.Pane) :=
  TinyNative.sum (fun j => max 0 (v j) * Shifted.height p j)

theorem height_nn (P : Vane.Pane) (j : Axis) : 0 ≤ Shifted.height P j :=
  le_max_left _ _

theorem markCost_nn (v : Axis → ℚ) (P : Vane.Pane) : 0 ≤ markCost v P := by
  rw [markCost,Native.sum_eq]
  exact sum_nonneg fun j _ => mul_nonneg (le_max_left ..) (height_nn ..)

def amount (f : Stream.Face) (s : Stream.Slice) (i : ℕ) (v : Axis → ℚ) :=
  (f.speed s i / 2^s.n) * markCost v (f.pane Native.table s i)

variable (z : Tile) {D : Rotation} {s : Stream.Slice} {u : ℝ} {i : ℕ} {x : Table}

theorem bin_bound {K : Bank.Rates} {v : Axis → ℚ} {k : Axis}
    (hv : ∀ j, K k j ≤ (v j:ℝ))
    (hc : Captured D x.1.1 (z.face.position s i))
    (hx : x ∈ z.bin s i D u) :
    billAt K k x ≤ (markCost v (z.face.pane Native.table s i):ℝ) := by
  rw [billAt_eq,markCost,Native.sum_eq,Rat.cast_sum]
  apply sum_le_sum
  intro j _
  rw [Rat.cast_mul,Rat.cast_max,Rat.cast_zero]
  refine mul_le_mul ((hv j).trans (le_max_right _ _)) ?_ (mark_nn j x) (le_max_left ..)
  have he : z.face.k.straight = z.C.straight := Native.straight_eq z.C
  have h := (hc.bound z.face.k.straight z.g).mark_le hx.1.2.1 j
  rw [he,← hx.1.1] at h
  rw [Stream.Face.pane,he]
  exact h

theorem fee {K : Bank.Rates} {v : Axis → ℚ} {k : Axis}
    (hv : ∀ j, K k j ≤ (v j:ℝ))
    (hh : s.h.interval.Holds D.h) (hw : s.w.interval.Holds D.w) (he : D.ε = 1)
    (hu : 0 ≤ u) (hm : u ≤ s.δ) (hs : (s.δ:ℝ) ≤ 1/10) (hi : i < 2^s.n) :
    Major (z.bin s i D u) (billAt K k)
      (u * (amount z.face s i v:ℝ)) := by
  let F : ℝ := markCost v (z.face.pane Native.table s i)
  let q := z.face.speed s i
  have hn : 0 ≤ (q:ℝ) :=
    Rat.cast_nonneg.mpr (z.speed_nn (Rat.cast_nonneg.mp (hu.trans hm)))
  have hf : 0 ≤ F := Rat.cast_nonneg.mpr (markCost_nn _ _)
  refine Major.widen (Major.strip z.C.straight z.g (z.strip D s i)
    (mul_nonneg hu hn) hf ?_) ?_
  · intro x hx
    have hc := z.coords hh hw he hu hm hs hi hx
    refine ⟨x.1.1,?_,hx.1.1,bin_bound z hv hc hx⟩
    refine ⟨?_,hx.2⟩
    have h0 := hx.1.2.2.2.1.1
    simp only [Strip.y,Tile.strip,one_mul]
    exact ⟨h0,z.rate_ok hc hx hu⟩
  rw [Tile.weight,sub_zero,amount]
  dsimp only [q,F]
  push_cast
  exact le_of_eq (by ring)

end Linear

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
