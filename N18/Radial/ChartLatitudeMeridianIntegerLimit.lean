import N18.Radial.ChartLatitudeMeridianIntegerCorner

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch

namespace Grid
open Pole

variable {B : Meridian.Band} {R : Frame} {c y : ℝ} {v w : Axis → ℚ}

def normalized (P : Vane.Pane) :=
  rat (Quick.down P.e.weights.low) = P.e.weights.low ∧
    rat (Quick.down P.e.weights.high) = P.e.weights.high

theorem integer_range (h : Bound B.P true true R) (he : Interior R)
    (hP : normalized B.P) (hc : c ∈ Icc (B.l:ℝ) B.r)
    (v w : Axis → ℚ) (q : ℚ) :
    bill mark (fun i => (v i:ℝ)) (northTag R) + c*
      (bill mark (fun i => (w i:ℝ)) (northTag R) -
        ((B.a:ℝ)+q)*Hats.height R) ≤
        (rat (Balance.bill (Meter.rate B.P) (Balance.pair v w B.l B.r)
          (Balance.ticket Native.table B q)):ℝ) := by
  rw [Balance.bill,← Rat.cast_add]
  rcases le_total (bill mark (fun i => (w i:ℝ)) (northTag R) -
    ((B.a+q:ℚ):ℝ)*Hats.height R) 0 with a|a
  · exact (add_le_add le_rfl (mul_le_mul_of_nonpos_right hc.1 a)).trans
      ((integer_corner h he hP.1 hP.2 v w (B.a+q) B.l).trans
        (Rat.cast_le.mpr (Arch.Fleet.rat_mono (le_max_left ..))))
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc.2 a)).trans
    ((integer_corner h he hP.1 hP.2 v w (B.a+q) B.r).trans
      (Rat.cast_le.mpr (Arch.Fleet.rat_mono (le_max_right ..))))

theorem integer_limit (hd : Billed B R c y v w)
    (h : Bound B.P true true R) (he : Interior R)
    (hP : normalized B.P) (hc : c ∈ Icc (B.l:ℝ) B.r)
    (ha : 0 ≤ B.a) (hy : y ≤ B.high) (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ B.b) :
    y ≤ (Balance.limit B.low B.high (Meter.rate B.P) (Balance.pair v w B.l B.r)
      (Balance.ticket Native.table B q):ℝ) := by
  let u := rat (Balance.bill (Meter.rate B.P) (Balance.pair v w B.l B.r)
    (Balance.ticket Native.table B q))
  have g := (ramp_support (Rat.cast_nonneg.mpr ha) (Rat.cast_nonneg.mpr hq)
    (Rat.cast_le.mpr hq') _ _).trans hd
  have hv := integer_range h he hP hc v w q
  have hs : ((B.a-q:ℚ):ℝ)*y ≤ u := by
    rw [Rat.cast_sub]
    dsimp only [u]
    linarith only [g,hv]
  change y ≤ ((if 0 < B.a-q then min B.high (u/(B.a-q))
    else if u < (B.a-q)*B.high then B.low else B.high : ℚ) : ℝ)
  split
  · next hl =>
    rw [Rat.cast_min,Rat.cast_div]
    exact le_min hy ((le_div_iff₀ (Rat.cast_pos.mpr hl)).mpr (by rwa [mul_comm]))
  next hl =>
    split
    · next lt =>
      have h1 : ((B.a-q:ℚ):ℝ) ≤ 0 := Rat.cast_nonpos.mpr (not_lt.mp hl)
      have h2 := (mul_le_mul_of_nonpos_left hy h1).trans hs
      rw [← Rat.cast_mul] at h2
      exact False.elim (lt.not_ge (Rat.cast_le.mp h2))
    exact hy

end Grid

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
