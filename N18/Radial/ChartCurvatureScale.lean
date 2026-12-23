import N18.Radial.ChartCurvatureMatrix

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Fixed

open Finset

theorem real_sum {ι : Type} [Fintype ι] (f : ι → ℤ) :
    real (∑ i, f i) = ∑ i, real (f i) := by
  simp only [real,Int.cast_sum,sum_div]

def signed (k : ℤ) (X : Interval) := if 0 ≤ k then k*X.b else k*X.a

theorem signed_ok (k : ℤ) {X : Interval} {x : ℝ} (h : X.Holds x) :
    (k:ℝ)*x ≤ real (signed k X) := by
  unfold signed
  split
  · rw [real_scale]
    exact mul_le_mul_of_nonneg_left h.2 (by exact_mod_cast ‹0 ≤ k›)
  · rw [real_scale]
    exact mul_le_mul_of_nonpos_left h.1 (by exact_mod_cast le_of_not_ge ‹¬0 ≤ k›)

def squareBound (M : Metric) (q : Cache24 ℤ) :=
  up (∑ i, ∑ j, signed (Cache24.read q i * Cache24.read q j) (entry M i j)) (unit^2)

theorem damp (a : ℤ) : real a / (unit:ℝ)^2 ≤ real (up a (unit^2)) := by
  have g := real_le (show a ≤ up a (unit^2)*(unit^2) by
    exact_mod_cast le_up a (pow_pos unit_pos 2))
  rw [div_le_iff₀ (pow_pos unit_cast 2)]
  simpa only [real,Int.cast_mul,Int.cast_pow,mul_div_right_comm] using g

theorem squareBound_ok (B : Index → Wave) (q : Cache24 ℤ) :
    energy B (fun i => real (Cache24.read q i)) ≤ real (squareBound (matrix B) q) := by
  unfold energy squareBound
  refine le_trans ?_ (damp _)
  simp only [real_sum,sum_div]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (signed_ok (Cache24.read q i * Cache24.read q j) (entry_ok B i j))
    (sq_nonneg (unit:ℝ)))
  rw [Int.cast_mul,real,real]
  exact le_of_eq (by ring)

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
