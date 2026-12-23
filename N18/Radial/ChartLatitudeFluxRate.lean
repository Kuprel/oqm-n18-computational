import N18.Radial.ChartLatitudeFluxCoords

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

theorem rate_ok (hc : Captured D x.1.1 (z.face.position s i))
    (hx : x ∈ z.bin s i D u) (hu : 0 ≤ u) :
    z.y D x.1.1 ≤ u * (z.face.speed s i:ℝ) := by
  let P := z.face.position s i
  have h := hx.1
  rw [Stream.Face.speed]
  split
  · next hr =>
      have hr' : z.C.root = 0 := by
        have := hr.1
        rw [face,Pole.Native.root_eq] at this
        exact this
      have hd : z.dir = -1 := by
        rw [← positive_dir,show z.pos = false from hr.2]
        rfl
      rw [y,hd,hr',Rat.cast_zero,mul_zero,sub_zero,neg_one_mul]
      exact neg_nonpos.mpr (rect_range D x.1.1).1.1
  split
  · next hn =>
      have hp : (P.raw.flip z.j).interval.Holds (Hats.height x.1.1) := by
        rw [Fast.Word.flip_ok,rect_height D,h.2.2.1]
        exact hc.raw.flip z.j
      have ht : real (P.raw.flip z.j).interval.b < 0 :=
        div_neg_of_neg_of_pos (by exact_mod_cast hn) unit_cast
      exact False.elim ((not_lt_of_ge (show 0 ≤ Hats.height x.1.1 from abs_nonneg _))
        (hp.2.trans_lt ht))
  have hq : (P.side.flip (!z.pos)).interval.Holds
      (-z.dir * side (rect D x.1.1).1 (rect D x.1.1).2) := by
    have he : sign (!z.pos) = -z.dir := by
      rw [← positive_dir]
      cases z.pos <;> norm_num [sign]
    rw [Fast.Word.flip_ok,← he]
    exact hc.side.flip _
  have hm := (Arch.hold_rat (a := P.side.flip (!z.pos)) hq).2
  rw [Rat.cast_add,Rat.cast_max,Rat.cast_zero,mul_add,mul_comm u (s.δ:ℝ)]
  apply h.2.2.2.2.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le_max le_rfl hm) hu)

theorem speed_nn (h : 0 ≤ s.δ) : 0 ≤ z.face.speed s i := by
  unfold Stream.Face.speed
  dsimp only
  split
  · exact le_rfl
  split
  · exact le_rfl
  exact add_nonneg h (le_max_left _ _)

end Tile

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
