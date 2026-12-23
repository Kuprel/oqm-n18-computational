import N18.Radial.ChartCut

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Mix
open Mesh Finset

variable {J K I : Type} [Fintype J] [Fintype K] (P : Mix J) (Q : Mix K)

def prod : Mix (J × K) where
  coeff j := P.coeff j.1 * Q.coeff j.2
  positive j := mul_nonneg (P.positive _) (Q.positive _)
  unit := by rw [Fintype.sum_prod_type]; simp only [← mul_sum,Q.unit,mul_one,P.unit]

theorem prod_value (v : J × K → ℝ) :
    (P.prod Q).value v = P.value fun j => Q.value (fun k => v (j,k)) := by
  simp only [value,prod,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem prod_comm (v : J × K → ℝ) :
    (P.prod Q).value v = Q.value fun k => P.value (fun j => v (j,k)) := by
  simp only [value,prod,Fintype.sum_prod_type,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem sum_smul (m : J → I → ℝ) :
    ∑ j, P.coeff j • m j = P.merge m := by
  ext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,merge,value]

theorem div_eq (v : J → ℝ) (a : ℝ) :
    P.value (fun j => v j / a) = P.value v / a := by
  simp only [value,← mul_div_assoc,Finset.sum_div]

theorem shift (v : J → ℝ) (a : ℝ) :
    P.value (fun j => v j + a) = P.value v + a := by
  rw [P.add,P.const]

theorem neg (v : J → ℝ) : P.value (fun j => -v j) = -P.value v := by
  simp only [value,mul_neg,sum_neg_distrib]

def step {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : Mix Bool where
  coeff i := if i then x else 1-x
  positive i := by split; exact h.1; exact sub_nonneg.mpr h.2
  unit := by simp

variable {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)

theorem step_value (f : Bool → ℝ) :
    (step hx).value f = blend x (f false) (f true) := by
  simp [value,step,blend,add_comm]

def pair := (step hx).prod (step hy)

theorem pair_value (f : Bool × Bool → ℝ) :
    (pair hx hy).value f = bilinear x y (f (false,false)) (f (false,true))
          (f (true,false)) (f (true,true)) := by
  simp only [pair,prod_value,step_value,bilinear]

end Chart.Mix
end
end N18.Interpolation.LabelLaw.Ball
