import N18.Radial.ChartLedger

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart
open Mesh N18.Interpolation.LabelLaw.Ball.Offers Finset

structure Mix (J : Type) [Fintype J] where
  coeff : J → ℝ
  positive : ∀ j, 0 ≤ coeff j
  unit : ∑ j, coeff j = 1

namespace Mix

variable {J K : Type} [Fintype J] (P : Mix J)

def value (v : J → ℝ) := ∑ j, P.coeff j * v j

def merge (m : J → K → ℝ) (k : K) := P.value fun j => m j k

theorem mono {u v : J → ℝ} (h : ∀ j, u j ≤ v j) : P.value u ≤ P.value v :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (P.positive j)

theorem const (v : ℝ) : P.value (fun _ => v) = v := by
  rw [value,← sum_mul,P.unit,one_mul]

theorem add (u v : J → ℝ) :
    P.value (fun j => u j + v j) = P.value u + P.value v := by
  simp only [value,mul_add,sum_add_distrib]

theorem sub (u v : J → ℝ) :
    P.value (fun j => u j - v j) = P.value u - P.value v := by
  simp only [value,mul_sub,sum_sub_distrib]

theorem blend_eq (u : J → ℝ) (x y : ℝ) :
    P.value (fun j => blend (u j) x y) = blend (P.value u) x y := by
  simp only [value,blend,mul_add,← mul_assoc,mul_sub,mul_one,sum_add_distrib,
    ← sum_mul,sum_sub_distrib,P.unit]

theorem joint_eq (r : J → ℝ) (ps : List Patch) (Y : Slices) :
    P.value (fun j => coupled (r j) ps Y) = coupled (P.value r) ps Y :=
  P.blend_eq _ _ _

theorem nonneg {m : J → K → ℝ} (hm : ∀ j i, 0 ≤ m j i) (i : K) : 0 ≤ P.merge m i :=
  sum_nonneg fun j _ => mul_nonneg (P.positive j) (hm j i)

theorem sum_eq [Fintype K] (m : J → K → ℝ) (w : K → ℝ) :
    P.value (fun j => ∑ i, w i * m j i) = ∑ i, w i * P.merge m i := by
  simp only [merge,value,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

end Mix
end Chart
end
end N18.Interpolation.LabelLaw.Ball
