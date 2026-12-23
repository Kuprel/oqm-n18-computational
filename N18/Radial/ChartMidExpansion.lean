import N18.Radial.ChartMidBivariate

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Cosine
open Real Power

/-- Cosine expansion evaluated from the indicated starting frequency. -/
def series (t : ℝ) : ℤ → P → ℝ
  | _,[] => 0
  | j,a::p => a*cos (j*t) + series t (j+1) p

theorem series_add (t : ℝ) (j : ℤ) (p q : P) :
    series t j (add p q) = series t j p + series t j q := by
  induction p generalizing q j with
  | nil => simp [add,series]
  | cons a p ih =>
    cases q with
    | nil => simp [add,series]
    | cons b q =>
      rw [add,series,ih,series,series,Rat.cast_add]
      ring

theorem series_scale (t : ℝ) (j : ℤ) (a : ℚ) (p : P) :
    series t j (Power.scale a p) = a*series t j p := by
  induction p generalizing j with
  | nil => simp [series,Power.scale]
  | cons b p ih =>
    change series t j (a*b::Power.scale a p) = _
    rw [series,ih,series,Rat.cast_mul]
    ring

theorem series_step (t : ℝ) (j : ℤ) (p : P) :
    series t (j-1) p + series t (j+1) p = 2*cos t*series t j p := by
  induction p generalizing j with
  | nil => simp [series]
  | cons b p ih =>
    have h : cos (((j-1:ℤ):ℝ)*t) + cos (((j+1:ℤ):ℝ)*t) = 2*cos (j*t)*cos t := by
      rw [Int.cast_sub,Int.cast_add,Int.cast_one,sub_mul,add_mul,one_mul,
        two_mul_cos_mul_cos]
    specialize ih (j+1)
    rw [add_sub_cancel_right] at ih
    rw [series,series,series,sub_add_cancel]
    linear_combination (b:ℝ)*h + ih

def down : P → P
  | [] => []
  | b::p => add (0::[b]) p

theorem series_down (t : ℝ) (p : P) : series t 0 (down p) = series t (-1) p := by
  cases p with
  | nil => rfl
  | cons b p =>
    rw [down,series_add]
    simp [series]

def expand : P → P
  | [] => []
  | a::p =>
    let u := expand p
    add [a] (Power.scale (1/2) (add (down u) (0::u)))

theorem expanded (t : ℝ) (p : P) :
    series t 0 (expand p) = Power.val (cos t) p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    simp only [expand,series_add,series_scale,series_down,series,Rat.cast_div,Rat.cast_one,
      Rat.cast_ofNat,Int.cast_zero,zero_mul,cos_zero,mul_one,add_zero,Rat.cast_zero,zero_add]
    have h := series_step t 0 (expand p)
    rw [zero_sub,zero_add,ih] at h
    rw [Power.val]
    linarith only [h]

end Cosine

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
