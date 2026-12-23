import N18.Radial.ChartTinyFocusBounds
import N18.Radial.ChartTinyFocusLongitude

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta

structure Bound (P : Vane.Pane) (s b : Bool) (R : Frame) : Prop where
  e : Arch.Encloses P.e s b R
  x : Phase.x R ∈ Icc (rat P.y.a:ℝ) (rat P.y.b:ℝ)

theorem Bound.hat {P : Vane.Pane} {s b : Bool} {R : Frame} (h : Bound P s b R) (k : Pole.KeyId) :
    Bank.hat k s b (Hats.height R) ≤ (Envelope.height P.e.caps k:ℝ) := by
  obtain ⟨v,he,hv⟩ := h.e.2
  have nn (i : Pole.KeyId) : 0 ≤ v i := by exact_mod_cast (Arch.hat_nn s b R i).trans (hv i)
  rw [he,Arch.collected nn]
  exact hv _

open Fixed Fixed.Interval
set_option maxRecDepth 3000
set_option maxHeartbeats 550000

namespace Patch

variable {B : Patch} {g : Base} {T : Tilt} {x : Table}

def pane (B : Patch) (g : Base) := Shifted.pane Pole.Native.table B.cell (B.point g)

theorem bound (h : Arch.Setup g T) (hg : B.Good) (hx : x ∈ B.slab.points T) :
    Bound (B.pane g) B.L.ring.C.straight B.L.ring.b x.1.1 := by
  have hz := Arch.hold_rat (a := (B.point g).z) (z_ok h hg hx)
  have hw : Phase.x x.1.1^2 ∈ Icc ((B.point g).weights.low:ℝ) (B.point g).weights.high :=
    Arch.hold_rat (a := (B.point g).angle) (angle_ok h hg hx)
  have hv := Arch.hold_rat (a := Vane.longitude (B.point g)) (longitude_ok h hg hx)
  have he : B.cell.p.b.k.straight = B.L.ring.C.straight := Pole.Native.straight_eq _
  rw [pane,Shifted.pane,Pole.Native.stash_eq]
  simp only [Position.roof,he]
  refine ⟨?_,?_⟩
  · exact Arch.encloses hz _ hw (Vector.replicate 3 0)
  dsimp only
  exact hv

end Patch

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
