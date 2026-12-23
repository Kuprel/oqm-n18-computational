import N18.Radial.ZonalLaw

namespace N18.Interpolation.LabelLaw
open MeasureTheory Set
noncomputable section

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem balance_integral (f g k a d b e : X → ℝ) (t r : ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hk : Integrable k μ)
    (ha : Integrable a μ) (hd : Integrable d μ) (hb : Integrable b μ)
    (he : Integrable e μ)
    (h₀ : (∫ x, f x ∂μ) = r) (h₁ : (∫ x, g x ∂μ) = ∫ x, k x ∂μ)
    (h₂ : (∫ x, a x ∂μ) = ∫ x, d x ∂μ) (h₃ : (∫ x, b x ∂μ) = ∫ x, e x ∂μ)
    {F : X → ℝ} (eq : ∀ x,
      F x = f x + (g x-k x) + t*(a x-d x) + (b x-e x)) :
    (∫ x, F x ∂μ) = r := by
  have hgk : Integrable (fun x => g x-k x) μ := hg.sub hk
  have had : Integrable (fun x => a x-d x) μ := ha.sub hd
  have hbe : Integrable (fun x => b x-e x) μ := hb.sub he
  have hfg : Integrable (fun x => f x + (g x-k x)) μ := hf.add hgk
  have htot : Integrable (fun x => f x+(g x-k x)+t*(a x-d x)) μ := hfg.add (had.const_mul t)
  rw [funext eq]
  dsimp only
  rw [integral_add htot hbe,integral_add hfg (had.const_mul t),
    integral_add hf hgk, integral_const_mul,
    integral_sub hg hk,integral_sub ha hd,integral_sub hb he,h₁,h₂,h₃,h₀]
  ring

structure Shape.Smooth (S : Shape) : Prop where
  k : Continuous S.K
  l : Continuous S.L
  r : Continuous S.R
  u : Continuous S.U
  v : Continuous S.V

/-- Three scalar transforms suffice. The third is applied to primitives
of the two transverse coefficients. -/
structure Shape.Transform (S : Shape) (μ : Measure X) (axis : X → Direction) : Prop where
  smooth : S.Smooth
  radial : Transfer μ axis S.K (fun x => x-S.R x)
  vertical : Transfer μ axis (fun x => x*S.L x) S.U
  primitive : ∃ f g, Continuous f ∧ Continuous g ∧ Transfer μ axis f g ∧
    (∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt f (S.L x) x) ∧
    (∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt g (S.V x) x)

variable [IsFiniteMeasure μ] {axis : X → Direction} {S : Shape}

theorem Shape.Smooth.int_first (h : S.Smooth) (A : Observable axis) (w : Direction) :
    Integrable (fun y => S.first w (axis y)) μ :=
  A.int_field (F := fun x z => S.R x-(w.z*S.U x+(z-w.z*x)*S.V x)) w (by
    have hr := h.r
    have hu := h.u
    have hv := h.v
    fun_prop)

theorem Shape.Smooth.int_second (h : S.Smooth) (A : Observable axis) (w : Direction) :
    Integrable (fun y => S.second w (axis y)) μ :=
  A.int_field (F := fun x z => S.K x+z*S.L x) w (by
    have hk := h.k
    have hl := h.l
    fun_prop)

def LinearMoment (μ : Measure X) (axis : X → Direction) : Prop :=
  ∀ w v, (∫ y, dot w (axis y)*sign (hemisphere axis v y) ∂μ) = dot w v/2

theorem Shape.Transform.moment (T : S.Transform μ axis) (A : Observable axis)
    (H : LinearMoment μ axis) (w v : Direction) :
    (∫ y, S.first w (axis y)*sign (hemisphere axis v y) +
        S.second w (axis y)*sign (rings axis v y) ∂μ) = dot w v/2 := by
  obtain ⟨p,q,hp,hq,ht,hd,he⟩ := T.primitive
  have hs := A.simple_rule v
  have hb := A.ring_rule v
  have hl := T.smooth.l
  have hv := T.smooth.v
  have hr := T.smooth.r
  have ix := A.int_proj (μ := μ) (f := fun x => x) w continuous_id
  have ik := A.int_proj (μ := μ) w T.smooth.k
  have ir := A.int_proj (μ := μ) (f := fun x => x-S.R x) w (by fun_prop)
  have il := A.int_proj (μ := μ) (f := fun x => x*S.L x) w (by fun_prop)
  have iu := A.int_proj (μ := μ) w T.smooth.u
  have idl := A.int_field (μ := μ) (F := fun x z => S.L x*(z-w.z*x)) w (by fun_prop)
  have idv := A.int_field (μ := μ) (F := fun x z => S.V x*(z-w.z*x)) w (by fun_prop)
  refine balance_integral _ _ _ _ _ _ _ w.z _
    (sign_integrable ix hs) (sign_integrable ik hb) (sign_integrable ir hs)
    (sign_integrable il hb) (sign_integrable iu hs) (sign_integrable idl hb)
    (sign_integrable idv hs) (H w v) (T.radial w v) (T.vertical w v)
    (ht.tangent A hp hq hl hv hd he w v) ?_
  intro y
  dsimp only [Shape.first,Shape.second]
  ring

def prepared (A : Observable axis) (H : LinearMoment μ axis)
    (model : Direction → Shape) (T : ∀ u, (model u).Transform μ axis) :
    Pure (both μ) (rule axis) :=
  channels axis model A.simple_rule A.ring_rule
    (fun u => (T u).smooth.int_first A)
    (fun u => (T u).smooth.int_second A)
    (fun u => (T u).moment A H)

end
end N18.Interpolation.LabelLaw
