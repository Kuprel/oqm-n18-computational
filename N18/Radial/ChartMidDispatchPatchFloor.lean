import N18.Radial.ChartMidDispatchChords
import N18.Radial.ChartMidDispatchSwingProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Slices.Patch

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Mesh Box First Fixed

structure Cut where
  j : ℕ
  n : ℕ
  k : ℕ
  m : ℕ

structure Within (D : Cut) (x y : ℝ) : Prop where
  hj : 0 < D.n
  hk : 0 < D.m
  xmem : Slices.Within D.j D.n x
  ymem : Slices.Within D.k D.m y

def floorAt (D : Cut) (f : Box.Pair → ℤ) :=
  Fast.Refine.Turn.segment D.k D.m
    (Fast.Refine.Turn.segment D.j D.n (f (false,false)) (f (true,false)))
    (Fast.Refine.Turn.segment D.j D.n (f (false,true)) (f (true,true)))

theorem floor_ok (f : Pair → ℤ) {D : Cut} {x y : ℝ}
    (h : Within D x y) (hy : y ∈ Icc (0:ℝ) 1) :
    real (floorAt D f) ≤ bilinear x y
      (real (f (false,false))) (real (f (false,true)))
      (real (f (true,false))) (real (f (true,true))) := by
  simp only [floorAt,Fast.Refine.Turn.segment_eq]
  exact (segment_ok _ _ h.hk h.ymem).trans ((blend_mono hy
    (segment_ok _ _ h.hj h.xmem) (segment_ok _ _ h.hj h.xmem)).trans_eq
    (by unfold bilinear blend; ring))

variable {F : Jet} {A : Four → Fixed.Series.Enclosure} {B : Four → Interval}
    {m : Four → ℤ} {D : Cut} {x y a b : ℝ}

/-- A lower bound on a rectangular part of a full cell. -/
theorem signed_slice (hf : F.Smooth) (ha : ∀ j, (A j).Contains F)
    (hb : ∀ j, (B j).Holds (F.val (Box.vertex j)))
    (hm : ∀ j : Four, m j ≤ lowerWord (B j) (A j) 0)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (part : Within D x y)
    (p : a ∈ Icc (0:ℝ) 1) (q : b ∈ Icc (0:ℝ) 1) :
    bilinear a b
      (real (floorAt D fun w => m (w,false,false)))
      (real (floorAt D fun w => m (w,false,true)))
      (real (floorAt D fun w => m (w,true,false)))
      (real (floorAt D fun w => m (w,true,true))) ≤
      F.val (make x y a b) := by
  have z : ∀ j, real ((B j).a - 0) ≤ F.val (Box.vertex j) := by
    intro j
    rw [sub_zero]
    exact (hb j).1
  have h := signed_lower (B:=B) (loss:=fun _ => 0) (m:=m) hf ha z hm
  have u := h.bound hx hy p q
  rw [stencil,Mix.prod_comm] at u
  simp only [Mix.pair_value] at u
  apply le_trans _ u
  have e (j : Pair) := floor_ok (fun w => m (w,j)) part hy
  exact blend_mono p (blend_mono q (e _) (e _)) (blend_mono q (e _) (e _))

end Chart.First.Slices.Patch
end
end N18.Interpolation.LabelLaw.Ball
