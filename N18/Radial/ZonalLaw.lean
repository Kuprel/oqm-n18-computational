import N18.Radial.ZonalDerivative

namespace N18.Interpolation.LabelLaw
open MeasureTheory Set
noncomputable section

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {axis : X → Direction}

def hemisphere (axis : X → Direction) (v : Direction) (y : X) :=
  bit (dot v (axis y))

def rings (axis : X → Direction) (v : Direction) (y : X) :=
  bit (roots (dot v (axis y)))

theorem bit_meas : Measurable bit := by
  have he : bit = fun x : ℝ => if 0 ≤ x then true else false := by
    funext x
    by_cases h : 0 ≤ x <;> simp [bit,h]
  rw [he]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

structure Observable (axis : X → Direction) : Prop where
  proj : ∀ w, Measurable fun y => dot w (axis y)
  height : Measurable fun y => (axis y).z

namespace Observable
variable (A : Observable axis)
include A

theorem simple_rule (v : Direction) : Measurable (hemisphere axis v) :=
  bit_meas.comp (A.proj v)

theorem ring_rule (v : Direction) : Measurable (rings axis v) := by
  have h : Continuous roots := by unfold roots; fun_prop
  exact bit_meas.comp (h.measurable.comp (A.proj v))

theorem int_field (w : Direction) {F : ℝ → ℝ → ℝ}
    (h : Continuous fun x : ℝ × ℝ => F x.1 x.2) :
    Integrable (fun y => F (dot w (axis y)) (axis y).z) μ := by
  let s := Icc (-1:ℝ) 1
  have hc : IsCompact s := isCompact_Icc
  obtain ⟨C,hC⟩ := (hc.prod hc).exists_bound_of_continuousOn h.continuousOn
  refine Integrable.of_bound (h.measurable.comp ((A.proj w).prodMk A.height)).aestronglyMeasurable
    C (ae_of_all _ fun y => ?_)
  exact hC (dot w (axis y),(axis y).z) ⟨dot_bounds w _,(axis y).z_bounds⟩

theorem int_proj (w : Direction) {f : ℝ → ℝ} (h : Continuous f) :
    Integrable (fun y => f (dot w (axis y))) μ :=
  A.int_field (F := fun x _ => f x) w (h.comp continuous_fst)

theorem derivative (w : Direction) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt f (g x) x)
    {r : X → Bool} (hr : Measurable r) :
    HasDerivAt (fun s => ∫ y, f (dot (move w s) (axis y))*sign (r y) ∂μ)
      (∫ y, (g (dot w (axis y))*((axis y).z-w.z*dot w (axis y)))*sign (r y) ∂μ) 0 := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  exact zonal_derivative axis w f g hd C
    (fun x hx => by rw [← Real.norm_eq_abs];exact hC x hx) (fun v => A.int_proj v hf) r hr
end Observable

/-- Replacing a polynomial on the rings by one on the hemispheres
preserves its integral against every zonal test of the indicated form. -/
def Transfer (μ : Measure X) (axis : X → Direction) (f g : ℝ → ℝ) : Prop :=
  ∀ w v, (∫ y, f (dot w (axis y))*sign (rings axis v y) ∂μ) =
    ∫ y, g (dot w (axis y))*sign (hemisphere axis v y) ∂μ

theorem Transfer.tangent (A : Observable axis) {f g l r : ℝ → ℝ}
    (E : Transfer μ axis f g) (hf : Continuous f) (hg : Continuous g)
    (hl : Continuous l) (hr : Continuous r)
    (hd : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt f (l x) x)
    (he : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt g (r x) x) (w v : Direction) :
    (∫ y, (l (dot w (axis y))*((axis y).z-w.z*dot w (axis y)))*
      sign (rings axis v y) ∂μ) =
    ∫ y, (r (dot w (axis y))*((axis y).z-w.z*dot w (axis y)))*
      sign (hemisphere axis v y) ∂μ := by
  have h := A.derivative (μ := μ) w hf hl hd (A.ring_rule v)
  have k := A.derivative (μ := μ) w hg hr he (A.simple_rule v)
  have e : (fun s => ∫ y, f (dot (move w s) (axis y))*sign (rings axis v y) ∂μ) =
      (fun s => ∫ y, g (dot (move w s) (axis y))*sign (hemisphere axis v y) ∂μ) :=
    funext fun s => E (move w s) v
  rw [e] at h
  exact h.unique k

end
end N18.Interpolation.LabelLaw
