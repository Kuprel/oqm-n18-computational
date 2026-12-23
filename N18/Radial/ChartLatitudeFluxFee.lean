import N18.Radial.ChartLatitudeFluxRate

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Curvature

open TinyNative.Delta Fixed Fixed.Interval
set_option maxRecDepth 8192

namespace Tile
variable (z : Tile) {D : Rotation} {s : Stream.Slice} {u : ℝ} {i : ℕ} {x : Table}

theorem bin_bill {K : Bank.Rates} {v : Axis → ℚ} {k : Axis}
    (hv : ∀ j, K k j ≤ (v j:ℝ))
    (hc : Captured D x.1.1 (z.face.position s i))
    (hx : x ∈ z.bin s i D u) :
    Arch.Directed.billAt K k x ≤
      (Shifted.bill v (z.face.pane Pole.Native.table s i):ℝ) := by
  have hu : Arch.Directed.billAt K k x ≤ bill mark (fun j => (v j:ℝ)) x := by
    rw [Arch.Directed.billAt_eq]
    refine sum_le_sum fun j _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hv j) (mark_nn j x)
  refine hu.trans ?_
  have he : z.face.k.straight = z.C.straight := Pole.Native.straight_eq z.C
  have hp := (hc.bound z.face.k.straight z.g).bill_le hx.1.2.1 v
  rw [he,← hx.1.1] at hp
  rw [Stream.Face.pane,he]
  exact hp

def strip (D : Rotation) (s : Stream.Slice) (i : ℕ) : Strip :=
  ⟨D,1,z.C.root,z.dir,Dyadic.grid s.n i,Dyadic.grid s.n (i+1),zero_lt_one,
    sq_eq_one_iff.mp z.dir_sq,Dyadic.grid_mono _ (Nat.le_succ _)⟩

theorem weight (D : Rotation) (s : Stream.Slice) (i : ℕ) :
    (z.strip D s i).weight = 1/(2:ℝ)^s.n := by
  simp [strip,Strip.weight,Dyadic.grid,add_div]

theorem fee {K : Bank.Rates} {v : Axis → ℚ} {k : Axis}
    (hv : ∀ j, K k j ≤ (v j:ℝ))
    (hh : s.h.interval.Holds D.h) (hw : s.w.interval.Holds D.w) (he : D.ε = 1)
    (hu : 0 ≤ u) (hm : u ≤ s.δ) (hs : (s.δ:ℝ) ≤ 1/10) (hi : i < 2^s.n) :
    Major (z.bin s i D u) (Arch.Directed.billAt K k)
      (u * (z.face.fee Pole.Native.table s i v:ℝ)) := by
  let F := max (0:ℝ) (Shifted.bill v (z.face.pane Pole.Native.table s i):ℝ)
  let q := z.face.speed s i
  have hn : 0 ≤ (q:ℝ) :=
    Rat.cast_nonneg.mpr (z.speed_nn (Rat.cast_nonneg.mp (hu.trans hm)))
  have hf : 0 ≤ F := le_max_left _ _
  refine Major.widen (Major.strip z.C.straight z.g (z.strip D s i)
    (mul_nonneg hu hn) hf ?_) ?_
  · intro x hx
    have hc := z.coords hh hw he hu hm hs hi hx
    refine ⟨x.1.1,?_,hx.1.1,(z.bin_bill hv hc hx).trans (le_max_right _ _)⟩
    refine ⟨?_,hx.2⟩
    have h0 := hx.1.2.2.2.1.1
    simp only [Strip.y,strip,one_mul]
    exact ⟨h0,z.rate_ok hc hx hu⟩
  rw [weight,sub_zero,Stream.Face.fee]
  dsimp only [q,F]
  split
  · next h => rw [h,Rat.cast_zero,mul_zero,mul_zero,mul_zero]
  push_cast
  exact le_of_eq (by ring)

end Tile

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
