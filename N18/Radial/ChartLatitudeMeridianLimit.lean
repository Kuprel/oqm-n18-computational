import N18.Radial.ChartLatitudeMeridianRates

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Meridian
set_option maxRecDepth 4096

variable {B : Meridian.Band} {R : Frame} {c y : ℝ} {p w : Axis → ℚ}

def Billed (B : Meridian.Band) (R : Frame) (c y : ℝ) (p w : Axis → ℚ) : Prop :=
  ramps B.a B.b (c*Hats.height R) y ≤
    bill mark (fun i => (p i:ℝ)) (northTag R) +
    c*bill mark (fun i => (w i:ℝ)) (northTag R)

theorem Billed.ceiling (hd : Billed B R c y p w)
    (h : Bound B.P true true R) (he : Interior R)
    (hc : c ∈ Icc (B.l:ℝ) B.r) (ha : 0 ≤ B.a) (hb : 0 ≤ B.b)
    (hy : y ≤ B.high) (s : ℚ) :
    y ≤ (B.ceiling Pole.Native.table p w s : ℝ) := by
  let q := max 0 (min B.b s)
  have hq : (0:ℝ) ≤ q := Rat.cast_nonneg.mpr (le_max_left ..)
  have hq' : (q:ℝ) ≤ B.b := Rat.cast_le.mpr (max_le hb (min_le_left ..))
  have g := (ramp_support (Rat.cast_nonneg.mpr ha) hq hq' _ _).trans hd
  have hv := h.range_price he hc p w q
  let v := B.bill Pole.Native.table p w q
  have hs : ((B.a-q:ℚ):ℝ)*y ≤ v := by
    rw [Rat.cast_sub]
    dsimp only [v]
    linarith only [g,hv]
  change y ≤ ((if 0 < B.a-q then min B.high (v/(B.a-q))
    else if v < (B.a-q)*B.high then B.low else B.high : ℚ) : ℝ)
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

theorem Billed.limit (hd : Billed B R c y p w)
    (h : Bound B.P true true R) (he : Interior R)
    (hc : c ∈ Icc (B.l:ℝ) B.r) (ha : 0 ≤ B.a) (hb : 0 ≤ B.b)
    (hy : y ≤ B.high) (s : ℚ) :
    y ≤ (B.limit Pole.Native.table p w s : ℝ) := by
  rw [Meridian.Band.limit,Rat.cast_min]
  exact le_min (hd.ceiling h he hc ha hb hy _) (hd.ceiling h he hc ha hb hy _)


end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
