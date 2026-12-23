import N18.Radial.ChartNominal

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed
open Phase

def axes : List Bank.Axis :=
  (List.finRange 22).flatMap fun i => [true,false].flatMap fun b =>
    (List.finRange 3).map fun j => (i,b,j)

theorem axes_mem (k : Bank.Axis) : k ∈ axes := by
  rcases k with ⟨i,b,j⟩
  cases b <;> simp [axes]

def largest (f : Bank.Axis → ℤ) (l : List Bank.Axis) :=
  l.foldr (fun k m => max (f k) m) 0

theorem max_nn (f : Bank.Axis → ℤ) (l : List Bank.Axis) : 0 ≤ largest f l := by
  induction l with
  | nil => exact le_rfl
  | cons k l ih => exact ih.trans (le_max_right _ _)

theorem below (f : Bank.Axis → ℤ) (k : Bank.Axis) : f k ≤ largest f axes := by
  have h := axes_mem k
  generalize axes = l at *
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rcases List.mem_cons.mp h with rfl|e
    · exact le_max_left _ _
    · exact le_trans (ih e) (le_max_right _ _)

def positive (x : ℤ) := max 0 x

theorem positive_ok (x : ℤ) : 0 ≤ real (positive x) := by
  rw [positive,real_max,real_zero]
  exact le_max_left _ _

def ratio (x y : ℤ) := up (x*unit) y

theorem ratio_le {x y : ℤ} (hy : 0 < y) :
    real x ≤ real (ratio x y) * real y := by
  have m := le_up (x*unit) hy
  rw [Int.cast_mul] at m
  rw [real,real,real,div_mul_div_comm,le_div_iff₀ (mul_pos unit_cast unit_cast),
    ← mul_assoc,div_mul_cancel₀ _ unit_cast.ne']
  exact m

end Chart.Fixed
end
end N18.Interpolation.LabelLaw.Ball
