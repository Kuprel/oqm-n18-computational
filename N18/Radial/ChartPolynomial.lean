import N18.Radial.ChartZoneSmooth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Poly
open Power

def rise : ℕ → P → P
  | _,[] => []
  | n,a::p => (a*((n:ℚ)+1)) :: rise (n+1) p

def diff (p : P) := rise 0 p.tail

theorem undo (n : ℕ) (p : P) : primitiveFrom n (rise n p) = p := by
  induction p generalizing n with
  | nil => rfl
  | cons a p ih =>
    rw [rise,primitiveFrom,ih,mul_div_cancel_right₀ _ (by positivity)]

theorem slope (p : P) (x : ℝ) :
    HasDerivAt (fun t => val t p) (val x (diff p)) x := by
  cases p with
  | nil => exact hasDerivAt_const x 0
  | cons a p =>
    have h := primitive_deriv (rise 0 p) x
    rw [Power.primitive,undo] at h
    simp only [Power.val,Rat.cast_zero,zero_add] at h
    exact h.const_add (a:ℝ)

def atJet (p : P) (F : Jet) : Jet :=
  F.comp (fun x => val x p) (fun x => val x (diff p)) (fun x => val x (diff (diff p)))

theorem smooth (p : P) {F : Jet} (hf : F.Smooth) : (atJet p F).Smooth :=
  hf.comp (fun _ _ => slope _ _) (fun _ _ => slope _ _)

end Poly
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
