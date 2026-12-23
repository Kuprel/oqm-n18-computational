import N18.Radial.ChartCurvatureFold

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Chord
variable (P : Bool → Bool → Box.Three) (tilt : Bool) (d : ℝ)
    {C Y : ℝ → ℝ} {l r : ℝ} {U : Set ℝ}
    (hs : U ⊆ Icc l r) (hc : ∀ x ∈ Icc l r, |C x| < 1)
    (f : Continuous C) (g : Continuous Y)
    (e : ∀ x ∈ U, ∀ a, State.At (fun y => track a tilt d (C y) (Y y)) x)

def series (C Y : ℝ → ℝ) (j : Two → ℝ) (x : ℝ) :=
  readout P tilt d (C x) (Y x) j

include hs hc f g e in
theorem under_series (j k : Two → ℝ)
    (hjk : ∀ J : ℝ → Two, ∀ z, Two.At J z → HasDerivAt (fun x => j (J x)) (k (J z)) z)
    (fj : ∀ J : Frame → Two, ∀ z, Two.Regular J z → ContinuousAt (fun t => j (J t)) z)
    (fk : ∀ J : Frame → Two, ∀ z, Two.Regular J z → ContinuousAt (fun t => k (J t)) z)
    (pk : ∀ J : ℝ × Frame → Two, ∀ z, Two.Regular J z → ContinuousAt (fun t => k (J t)) z) :
    UnderIntegral tableLaw U (series P tilt d C Y j) (series P tilt d C Y k) := by
  apply pair_under
  intro a
  apply pair_under
  intro s
  refine sign_under (s := fold) ?_ fold_meas (fun i => (fold_abs i).le)
  let T := fun x R => (track a tilt d (C x) (Y x)).curve (P s) R
  change UnderIntegral uniform U (fun x R => j (T x R)) (fun x R => k (T x R))
  have v (x) (hx : x ∈ U) (R) : Two.Regular (T x) R :=
    (track_regular a tilt d continuousAt_const continuousAt_const
       (hc x (hs hx))).curve_ok continuousAt_id (P s)
  refine under hs (fun x hx => continuous_iff_continuousAt.mpr fun R => fj _ _ (v x hx R))
    (fun x hx => continuous_iff_continuousAt.mpr fun R => fk _ _ (v x hx R)) ?_
    (fun x hx R => hjk _ _ ((e _ hx a).curve_d (P s) R))
  intro z hz
  have u := track_regular a tilt d
    (f.comp continuous_fst).continuousAt (g.comp continuous_fst).continuousAt (hc z.1 hz.1)
  exact (pk _ z (u.curve_ok continuousAt_snd (P s))).continuousWithinAt

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
