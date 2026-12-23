import N18.Radial.PowerTransfer
import N18.Radial.PowerPrimitive

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

open Power

structure Data where
  K : P
  L : P
  R : P
  U : P
  V : P
  ρ : ℚ

namespace Data

variable (d : Data)

def transforms : Bool :=
  matchTest d.K (Power.sub [0,1] d.R) &&
  matchTest (0::d.L) d.U &&
  matchTest (primitive d.L) (primitive d.V)

structure Signs : Prop where
  nonneg : 0 ≤ (d.ρ:ℝ)
  plus : ∀ x ∈ Icc (-1:ℝ) 1, ∃ a, 0 ≤ a ∧ val x d.K+val x d.L = roots x*a
  minus : ∀ x ∈ Icc (-1:ℝ) 1, ∃ a, 0 ≤ a ∧ val x d.K-val x d.L = roots x*a
  radial : ∀ x ∈ Icc (-1:ℝ) 1, ∃ a, 0 ≤ a ∧ val x d.R-d.ρ*x = x*a
  gap : ∀ x ∈ Icc (-1:ℝ) 1,
    (val x d.U)^2+(1-x^2)*(val x d.V)^2 ≤ (val x d.R-d.ρ*x)^2

def model (h : d.Signs) : Shape where
  K := fun x => val x d.K
  L := fun x => val x d.L
  R := fun x => val x d.R
  U := fun x => val x d.U
  V := fun x => val x d.V
  ρ := (d.ρ:ℝ)
  nonneg := h.nonneg
  plus := h.plus
  minus := h.minus
  radial := h.radial
  gap := h.gap

theorem verified (h : d.Signs) (ht : d.transforms = true) :
    (d.model h).Transform uniform axis := by
  simp only [transforms,Bool.and_eq_true] at ht
  obtain ⟨⟨a,b⟩,c⟩ := ht
  refine ⟨⟨cont _,cont _,cont _,cont _,cont _⟩,?_,?_,?_⟩
  · have e : (fun x => val x (Power.sub [0,1] d.R)) = fun x => x-val x d.R := by
      funext x
      rw [val_sub,id_val]
    have hr := transfer_of_check a
    rw [e] at hr
    exact hr
  · have e : (fun x => val x (0::d.L)) = fun x => x*val x d.L := by
      funext x
      rw [val,Rat.cast_zero,zero_add]
    have hu := transfer_of_check b
    rw [e] at hu
    exact hu
  · exact ⟨_,_,cont _,cont _,transfer_of_check c,fun x _ => primitive_deriv _ x,
      fun x _ => primitive_deriv _ x⟩

end Data

end
end N18.Interpolation.LabelLaw.Ball
