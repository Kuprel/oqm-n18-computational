import N18.Radial.ChartJetChain

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


namespace Jet
variable {F : Jet}

def sin (F : Jet) := F.comp Real.sin Real.cos (fun t => -Real.sin t)
def cos (F : Jet) := F.comp Real.cos (fun t => -Real.sin t) (fun t => -Real.cos t)
def inv (F : Jet) := F.comp (fun t => t⁻¹) (fun t => -(t^2)⁻¹) (fun t => 2/t^3)
def sqrt (F : Jet) := F.comp Real.sqrt (fun t => 1/(2*Real.sqrt t))
  (fun t => -1/(4*Real.sqrt t ^ 3))

theorem Smooth.sin (hf : F.Smooth) : F.sin.Smooth :=
  hf.comp (fun _ _ => Real.hasDerivAt_sin _) (fun _ _ => Real.hasDerivAt_cos _)

theorem Smooth.cos (hf : F.Smooth) : F.cos.Smooth :=
  hf.comp (fun _ _ => Real.hasDerivAt_cos _) (fun _ _ => (Real.hasDerivAt_sin _).neg)

theorem Smooth.inv (hf : F.Smooth) (hn : ∀ x ∈ cube Pair, F.val x ≠ 0) : F.inv.Smooth := by
  apply hf.comp (fun x hx => hasDerivAt_inv (hn x hx))
  intro x hx
  have a := hn x hx
  have d := ((((hasDerivAt_id' (F.val x)).fun_pow 2).inv (pow_ne_zero 2 a)).neg)
  exact d.congr_deriv (by norm_num; field_simp)

theorem Smooth.sqrt (hf : F.Smooth) (hn : ∀ x ∈ cube Pair, 0 < F.val x) : F.sqrt.Smooth := by
  apply hf.comp (fun x hx => Real.hasDerivAt_sqrt (hn x hx).ne')
  intro x hx
  have a := Real.sqrt_pos.mpr (hn x hx)
  have d := (hasDerivAt_const (F.val x) (1:ℝ)).div
    ((Real.hasDerivAt_sqrt (hn x hx).ne').const_mul 2) (by exact (mul_pos two_pos a).ne')
  exact d.congr_deriv (by field_simp; ring)

end Jet
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
