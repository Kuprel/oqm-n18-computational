import N18.Radial.ChartTinyArchSaltAverage

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Signed
open Skewed
set_option maxRecDepth 3000
set_option maxHeartbeats 425000

open Finset

def mix (a b x : ℝ) := ((1+x)*a + (1-x)*b)/2

def envelope (k l : Fin 22) (a b : ℝ) (i j : Fin 3) :=
  max (mix a b (floorAt k l i j)) (mix a b (Arch.Orbit.share i j))

theorem mixed (R S : Frame) (a b : ℝ) (f : Fin 3 → Fin 3 → ℝ) :
    mix a b (Phase.average R S f) =
      Phase.average R S (fun i j => mix a b (f i j)) := by
  have e (i j : Fin 3) :
      Phase.widths R i * Phase.widths S j * mix a b (f i j) =
      (a+b)/2 * (Phase.widths R i * Phase.widths S j) +
      (a-b)/2 * (Phase.widths R i * Phase.widths S j * f i j) := by
    unfold mix
    ring
  simp only [Phase.average,e,sum_add_distrib,← mul_sum,Phase.widths_one,mul_one]
  unfold mix
  ring

theorem interpolated {R S : Frame} {k l : Fin 22}
    (hR : Interior R) (hS : Interior S)
    (hr : Phase.x R ≤ edge k) (hs : Phase.x S ≤ edge l) (a b : ℝ) :
    Phase.tensor R S (fun i j => if i.1 = j.1 then a else b) ≤
      Phase.tensor R S (fun i j => envelope k l a b i.2 j.2) := by
  rw [Phase.tensor_left R S (fun s t => if s = t then a else b),
    Phase.tensor_right R S (envelope k l a b)]
  refine le_trans (b := mix a b (Phase.x R * Phase.x S)) (le_of_eq ?_) ?_
  · simp [Phase.sideWeight,mix]
    ring
  rcases le_total a b with e|e
  · have h := lower_bound hR hS hr hs
    refine le_trans (b := mix a b (Phase.average R S (floorAt k l))) ?_ ?_
    · unfold mix
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]
    rw [mixed]
    exact average_mono _ _ (fun _ _ => le_max_left ..)
  have h := (le_abs_self _).trans (Arch.Orbit.share_bound R S)
  refine le_trans (b := mix a b (Phase.average R S Arch.Orbit.share)) ?_ ?_
  · unfold mix
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]
  rw [mixed]
  exact average_mono _ _ (fun _ _ => le_max_right ..)

end Signed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
