import N18.Radial.ChartFeatures

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed
open Bank Mesh Real

def normalized (x : ℝ) := min 1 (x/(19/200)) / (381/400)

theorem normalized_eq (x : ℝ) :
    normalized x = min x (19/200) / ((19/200)*(381/400)) := by
  unfold normalized
  rcases le_total x (19/200) with h|h
  · rw [min_eq_left h,min_eq_right ((div_le_one (by norm_num)).mpr h),div_div]
  · rw [min_eq_right h,min_eq_left ((one_le_div (by norm_num)).mpr h)]
    norm_num

theorem normalized_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ normalized x := by
  rw [normalized_eq]
  positivity

theorem normalized_at (y : ℝ) : normalized (sin y) = massAt y := normalized_eq _

def nominal (X : Interval) :=
  (Interval.times 400 (((Interval.times 200 X).quo 19).cutoff)).quo 381

theorem nominal_ok {X : Interval} {x : ℝ} (h : X.Holds x) :
    (nominal X).Holds (normalized x) := by
  have e := ((((h.times 200).quo (by decide : (0:ℤ)<19)).cutoff).times 400).quo
    (by decide : (0:ℤ)<381)
  push_cast at e
  rw [show (200:ℝ)*x/19 = x/(19/200) by ring] at e
  rw [normalized,show ∀ y : ℝ, y/(381/400)=400*y/381 from fun y => by ring]
  exact e

def den (j : Fin 22) :=
  if j.val < 9 then nominal (Circle.level j) else Interval.block 0

theorem den_ok (a : Bank.Axis) : (den a.1).Holds (denom a) := by
  rw [den,denom]
  split
  · rw [min_comm]
    exact nominal_ok (Circle.level_ok _)
  · simpa using Interval.block_ok 0

theorem denom_nn (a : Bank.Axis) : 0 ≤ denom a := by
  rw [denom]
  split
  · rw [min_comm]
    apply normalized_nn
    exact (Lattice.hats a.1).left.trans (Lattice.hats a.1).mid
  · exact le_rfl

set_option maxRecDepth 8192
theorem den_pos : ∀ j : Fin 22, 0 < j.val → j.val < 9 → 0 < (den j).a := by decide +kernel

end Chart.Fixed
end
end N18.Interpolation.LabelLaw.Ball
