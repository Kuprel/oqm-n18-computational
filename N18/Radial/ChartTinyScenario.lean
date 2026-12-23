import N18.Radial.ChartTinyPanel
import N18.Radial.ChartTinyClose

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Schur Mesh Bank Threshold N18.Interpolation.LabelLaw.Ball.Offers


/-- The two price rules used by the cut, recorded in the common
rotated coordinates. -/
structure Scenario where
  T : Tilt
  P : Source
  step : ℝ
  f : Table → ℝ
  nz : step ≠ 0
  nonneg : ∀ x, 0 ≤ f x
  integ : Integrable f tableLaw
  price : ∀ {R : Frame}, Interior R → ∀ s b, f (tag s b R) =
    surface P.law step T.c T.t s b (latitude R) (longitude R)

namespace Scenario
variable {p t : ℝ} (hp : 1/2 ≤ p) (ht : t ∈ Icc (0:ℝ) 1)

def inner (hq : p ≤ 53/100) : Scenario where
  T := ⟨N18.bias p,t,by unfold N18.bias; constructor <;> linarith only [hp,hq],ht⟩
  P := Source.inner
  step := 3/50
  f := required hp hq (tilt t ht)
  nz := by norm_num
  nonneg := fun _ => add_nonneg (le_max_left _ _) (le_max_left _ _)
  integ := demand_integrable hp hq _
  price := fun hR s b => required_eq hp ht hR hq s b

def outer (hq : p ≤ 107/200) : Scenario where
  T := ⟨N18.bias p,t,by unfold N18.bias; constructor <;> linarith only [hp,hq],ht⟩
  P := Source.outer
  step := 7/100
  f := Bridge.needed hp hq (tilt t ht)
  nz := by norm_num
  nonneg := fun _ => add_nonneg (le_max_left _ _) (le_max_left _ _)
  integ := Bridge.needed_int hp hq _
  price := fun hR s b => needed_eq hp ht hR hq s b

variable (Q : Scenario)

def residual (v : Axis → ℝ) := debit Q.f Q.T.c v

theorem residual_int (v : Axis → ℝ) : Integrable (Q.residual v) tableLaw :=
  debit_int Q.integ _ _

theorem north {R : Frame} (hR : Interior R) {v : Axis → ℝ} {a A L : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hL : 0 ≤ L) (hl : L ≤ 2*a)
    (discount : a ≤ A*(1-4*Q.T.c))
    (fee : bill mark v (northTag R) ≤ L * Hats.height R)
    (rate : ∀ b, A ≤ Q.T.rate .axis R b Q.P Q.step) :
    net a L (Q.T.c*Q.T.tangent R) (Q.T.xi R) ≤ Q.residual v (northTag R) := by
  rw [residual,debit,northTag,Q.price hR]
  refine Q.T.north_charge R hR Q.P Q.nz ha hA hL hl discount ?_ rate
  rw [mul_left_comm L]
  exact mul_le_mul_of_nonneg_left fee Q.T.bias.1

theorem partner {R : Frame} (hR : Interior R) {v : Axis → ℝ}
    (zero : ∀ i, Tiny.partner i → v i = 0) (C : Circle) (b : Bool)
    (other : (C.straight,b) ≠ (true,true)) {a l d : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (sep : d = 0 ∨ l = 0)
    (shift : d-l ≤ Q.T.drift C R b) (near : Q.T.c*l ≤ Q.T.radius C R)
    (rate : ∀ i, a ≤ Q.T.rate C R i Q.P Q.step) :
    net a 0 (Q.T.c*d) (Q.T.radius C R-Q.T.c*l) ≤
      Q.residual v (tag C.straight b R) := by
  have he : ¬primary (tag C.straight b R) := other
  rw [residual,debit,bill_partner zero he,mul_zero,sub_zero,Q.price hR]
  refine le_trans ?_ (Q.T.flat_le C R b hR Q.P Q.nz ha rate)
  rw [net_eq,zero_mul,sub_zero,Q.T.offset_eq]
  have hs := mul_le_mul_of_nonneg_left shift Q.T.bias.1
  have h₁ : Q.T.radius C R - Q.T.c*l + Q.T.c*d ≤ Q.T.radius C R + Q.T.c*Q.T.drift C R b := by
    linarith only [hs]
  refine mul_le_mul_of_nonneg_left (max_le ?_ (h₁.trans (le_max_right _ _))) ha
  rcases sep with e|e
  · have h₂ := add_nonneg (sub_nonneg.mpr near) (mul_nonneg Q.T.bias.1 hd)
    rw [e,mul_zero,mul_zero]
    exact h₂.trans (h₁.trans (le_max_right _ _))
  refine le_trans ?_ (le_max_left _ _)
  rw [e,sub_zero] at hs
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

end Scenario

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
