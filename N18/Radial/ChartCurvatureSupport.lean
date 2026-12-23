import N18.Radial.ChartCurvatureBill

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Chord

variable (P : Bool → Bool → Box.Three) (tilt : Bool) (d : ℝ)
    {C Y : ℝ → ℝ} {l r u v K : ℝ} {U : Set ℝ}

theorem along_series (hs : U ⊆ Icc l r) (ho : IsOpen U)
    (hc : ∀ x ∈ Icc l r, |C x| < 1) (f : Continuous C) (g : Continuous Y)
    (e : ∀ x ∈ U, ∀ a, State.At (fun y => track a tilt d (C y) (Y y)) x)
    (hi : Icc u v ⊆ U) (hb : ∀ x ∈ Icc u v, bill P tilt d (C x) (Y x) ≤ K)
    {E : Set Table} (hE : MeasurableSet E) (p q : ℝ) :
    Support (fun x => p+q*x+amount E (series P tilt d C Y Two.f x)) K u v := by
  have h₁ := under_series P tilt d hs hc f g e Two.f Two.g (fun _ _ h => h.1)
    (fun _ _ h => h.f) (fun _ _ h => h.g) (fun _ _ h => h.g)
  have h₂ := under_series P tilt d hs hc f g e Two.g Two.k (fun _ _ h => h.2)
    (fun _ _ h => h.g) (fun _ _ h => h.k) (fun _ _ h => h.k)
  refine demand_support h₁ h₂ ho hi ?_ _ _ (pick_meas hE true) (pick_meas hE false)
    (pick_mem E true) (pick_mem E false) p q
  intro x hx
  exact (bill_eq P tilt d (C x) (Y x) (h₂.target x (hi hx))).trans_le (hb x hx)

theorem source_integrable (c y : ℝ) (hc : |c| < 1) :
    Integrable (readout P tilt d c y Two.f) tableLaw := by
  have h (s a : Bool) : Integrable (fun R => readout P tilt d c y Two.f ((R,s),a)) uniform := by
    refine times_sign fold_meas (fun R => (fold_abs R).le) (continuous_integrable ?_)
    refine continuous_iff_continuousAt.mpr fun R => ?_
    exact ((track_regular a tilt d continuousAt_const continuousAt_const hc).curve_ok
      (continuousAt_id (x := R)) (P s)).f
  exact integrable_both.mpr ⟨integrable_both.mpr ⟨h _ _,h _ _⟩,
    integrable_both.mpr ⟨h _ _,h _ _⟩⟩

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
