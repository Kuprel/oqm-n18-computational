import N18.Radial.ChartTinyFocusCapture
import N18.Radial.ChartTinyFocusPane

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta Fixed Fixed.Interval
set_option maxRecDepth 3000
set_option maxHeartbeats 650000

structure Captured (D : Curvature.Rotation) (R : Frame) (P : Position) : Prop where
  f : P.f.interval.Holds (rect D R).1
  raw : P.raw.interval.Holds (zCoord D (rect D R).1 (rect D R).2)
  z : P.z.interval.Holds (Hats.height R)
  num : P.num.interval.Holds (xCoord D (rect D R).1 (rect D R).2)
  e : P.e.interval.Holds (foldSign D R)
  side : P.side.interval.Holds (Tiny.side (rect D R).1 (rect D R).2)

variable {D : Curvature.Rotation} {R : Frame}

theorem folded_ok {Z : Fast.Word} (h : Z.interval.Holds (zCoord D (rect D R).1 (rect D R).2)) :
    (TinyNative.Delta.fold Z).interval.Holds (foldSign D R) := by
  have hn : 0 ≤ foldSign D R * zCoord D (rect D R).1 (rect D R).2 := by
    rw [← rect_height]; exact abs_nonneg _
  have he := sq_eq_one_iff.mp (fold_sq D R)
  rw [Arch.folded]
  split
  · next p =>
    have hh : 0 < real Z.interval.a := div_pos (by exact_mod_cast p) unit_cast
    rcases he with a|a
    · rw [a]; exact one_ok
    rw [a] at hn
    linarith only [hn,h.1,hh]
  split
  · next p =>
    have hh : real Z.interval.b < 0 := div_neg_of_neg_of_pos (by exact_mod_cast p) unit_cast
    rcases he with a|a
    · rw [a] at hn
      linarith only [hn,h.2,hh]
    rw [a]; exact one_ok.opp
  exact one_ok.sym (by rcases he with a|a <;> simp [a])

theorem capture_ok {h w ε f lon : Fast.Word} {e : Option Bool}
    (hh : h.interval.Holds D.h) (hw : w.interval.Holds D.w) (hε : ε.interval.Holds D.ε)
    (hf : f.interval.Holds (rect D R).1)
    (hl : lon.interval.Holds (Real.cos (Real.pi*(rect D R).2)))
    (he : ∀ b, e = some b → foldSign D R = sign b) :
    Captured D R (Shifted.capture h w ε f lon e) := by
  let r := f.clamp
  let v := r.normal.prod lon
  let z := (h.prod r).add (w.prod v)
  let y := ε.prod ((w.prod r).sub (h.prod v))
  let E := match e with
    | none => TinyNative.Delta.fold z
    | some b => Fast.Word.one.flip b
  have h0 := (rect_range D R).1
  have hr : r.interval.Holds (rect D R).1 := by
    rw [show r = f.clamp from rfl,Fast.Word.clamp_ok]
    exact hf.clamp h0
  have hv : v.interval.Holds (side (rect D R).1 (rect D R).2) := by
    rw [show v = r.normal.prod lon from rfl,Fast.Word.prod_ok,Fast.Word.normal_ok]
    exact (hr.normal (by rw [abs_of_nonneg h0.1]; exact h0.2)).mul hl
  have hz : z.interval.Holds (zCoord D (rect D R).1 (rect D R).2) := by
    simp only [z,Fast.Word.add_ok,Fast.Word.prod_ok]
    exact (hh.mul hr).add (hw.mul hv)
  have hy : y.interval.Holds (xCoord D (rect D R).1 (rect D R).2) := by
    simp only [y,Fast.Word.prod_ok,Fast.Word.sub_ok]
    exact hε.mul ((hw.mul hr).sub (hh.mul hv))
  have ht : E.interval.Holds (foldSign D R) := by
    unfold E
    cases p : e with
    | none => exact folded_ok hz
    | some b =>
      dsimp only
      rw [he b p,Fast.Word.flip_ok,Fast.Word.one_ok]
      simpa only [mul_one] using one_ok.flip b
  have hu : (E.prod z).clamp.interval.Holds (Hats.height R) := by
    rw [Fast.Word.clamp_ok,Fast.Word.prod_ok]
    refine Holds.clamp ?_ ⟨abs_nonneg _,zed_bound _⟩
    rw [rect_height D]
    exact ht.mul hz
  unfold Shifted.capture
  constructor <;> dsimp only
  · exact hr
  · exact hz
  · exact hu
  · exact hy
  · exact ht
  exact hv

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
