import N18.Radial.ChartTinyArchQuick

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Fleet
open TinyNative.Delta.Quick

theorem price3_mono : Monotone price3 :=
  fun _ _ h => div_le_div_of_nonneg_right (Int.cast_le.mpr h) cube_q.le

theorem priced (x y : ℤ) (p : Prices) (j : KeyId) :
    price3 (Quick.price x y (p.get j)) =
      (Weights.mk (rat x) (rat y)).price ((labels p).get j) := by
  simp only [Quick.price,Weights.price,price3_mono.map_max,pair_eq]

def adjust (z : ℚ × ℤ) : ℤ × ℤ := (Quick.up z.1,z.2)

def standard (z : ℚ × ℤ) : ℚ × ℚ := (z.1,price3 z.2)

def lo (vs : List (ℤ × ℤ)) (x : ℤ := 100*cube) := vs.foldl (fun a y => min a y.2) x

def hi (vs : List (ℤ × ℤ)) (x : ℤ := 0) := vs.foldl (fun a y => max a y.2) x

theorem lo_le {z : ℤ × ℤ} {vs : List (ℤ × ℤ)} (hz : z ∈ vs) (x : ℤ) :
    lo vs x ≤ z.2 := by
  have mono (ys : List (ℤ × ℤ)) (a : ℤ) : lo ys a ≤ a := by
    induction ys generalizing a with
    | nil => exact le_rfl
    | cons y ys ih => exact (ih (min a y.2)).trans (min_le_left _ _)
  induction vs generalizing x with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hz with rfl|h
    · exact (mono ys _).trans (min_le_right _ _)
    exact ih h _

theorem lo_eq (vs : List (ℚ × ℤ)) (x : ℤ) :
    price3 (lo (vs.map adjust) x) = (vs.map standard).foldl (fun a y => min a y.2) (price3 x) := by
  induction vs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [lo,List.map_cons,List.foldl_cons] at ih ⊢
    rw [ih,price3_mono.map_min]
    rfl

theorem hi_eq (vs : List (ℚ × ℤ)) (x : ℤ) :
    price3 (hi (vs.map adjust) x) = (vs.map standard).foldl (fun a y => max a y.2) (price3 x) := by
  induction vs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [hi,List.map_cons,List.foldl_cons] at ih ⊢
    rw [ih,price3_mono.map_max]
    rfl

def price4 (x : ℤ) := (x:ℚ) / ((radix:ℚ)*cube)

theorem price4_mono : Monotone price4 :=
  fun _ _ h => div_le_div_of_nonneg_right (Int.cast_le.mpr h) (mul_pos radix_q cube_q).le

theorem price43 (x : ℤ) : price4 (radix*x) = price3 x := by
  rw [price4,Int.cast_mul,price3]
  exact mul_div_mul_left _ _ radix_q.ne'

theorem delta4 (x y z : ℤ) :
    price4 (x*(y-z)) = rat x * (price3 y - price3 z) := by
  rw [price4,Int.cast_mul,Int.cast_sub,rat,price3,price3,← sub_div,div_mul_div_comm]
  rfl

theorem price4_sum (xs : List ℤ) : price4 xs.sum = (xs.map price4).sum := by
  induction xs with
  | nil => simp [price4]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,← ih]
    simp [price4,add_div]

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
