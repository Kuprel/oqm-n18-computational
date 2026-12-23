import N18.Radial.ChartMidMeridianHarborSlope

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1150000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

namespace Harbor

def charge (P : PatchBox) (z : Window) (p : Bounds) (t c : ℚ) :=
  p.high - p.low + (z.high - z.low)*t +
    c*spread P z*(1+P.lo^2-2*P.lo*t)

def cap (P : PatchBox) (z : Window) (p : Bounds) :=
  let m := fun t => max (charge P z p t P.small / P.small) (charge P z p t P.large / P.large)
  max (m P.lo) (m P.hi)

def limit (P : PatchBox) (z : Window) (p : Bounds) (t c : ℝ) :=
  (p.high:ℝ)-p.low + ((z.high:ℝ)-z.low)*t +
    c*spread P z*(1+(P.lo:ℝ)^2-2*P.lo*t)

variable {P : PatchBox} {T : Tilt}

theorem fee_at (z : Window) (p : Bounds) {t c : ℚ} (hc : 0 < c)
    (h : charge P z p t c / c ≤ cap P z p) :
    limit P z p t c ≤ (c:ℝ)*cap P z p := by
  have e := (div_le_iff₀ hc).mp h
  rw [mul_comm] at e
  unfold limit
  unfold charge at e
  exact_mod_cast e

theorem fee_along (z : Window) (p : Bounds) (h : P.contains T) (t : ℝ)
    (a : limit P z p t P.small ≤ (P.small:ℝ)*cap P z p)
    (b : limit P z p t P.large ≤ (P.large:ℝ)*cap P z p) :
    limit P z p t T.c ≤ T.c*cap P z p := by
  let x := (p.low:ℝ)-p.high-((z.high:ℝ)-z.low)*t
  let y := (cap P z p:ℝ) - spread P z*(1+(P.lo:ℝ)^2-2*P.lo*t)
  unfold limit at *
  have k := linear_nonneg h.2 x y (by dsimp [x,y]; linarith only [a])
    (by dsimp [x,y]; linarith only [b])
  dsimp only [x,y] at k
  linarith only [k]

theorem fee_bound (z : Window) (p : Bounds) (h : P.contains T) (hv : valid P = true) :
    limit P z p T.t T.c ≤ T.c*cap P z p := by
  have a := (of_decide_eq_true hv).2.1
  have b : 0 < P.large := a.trans_le (Rat.cast_le.mp (h.2.1.trans h.2.2))
  have e := fee_along z p h (P.lo:ℝ) (fee_at z p a (le_max_of_le_left (le_max_left ..)))
    (fee_at z p b (le_max_of_le_left (le_max_right ..)))
  have f := fee_along z p h (P.hi:ℝ) (fee_at z p a (le_max_of_le_right (le_max_left ..)))
    (fee_at z p b (le_max_of_le_right (le_max_right ..)))
  let x := (p.low:ℝ)-p.high + T.c * ((cap P z p:ℝ) - spread P z*(1+(P.lo:ℝ)^2))
  let y := (z.low:ℝ)-z.high + T.c * spread P z * (2*P.lo)
  unfold limit at *
  have k := linear_nonneg h.1 x y (by dsimp [x,y]; linarith only [e])
    (by dsimp [x,y]; linarith only [f])
  dsimp only [x,y] at k
  linarith only [k]

end Harbor
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
