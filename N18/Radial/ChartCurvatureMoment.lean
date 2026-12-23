import N18.Radial.ChartPackedTicket

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

def atRat (x : ℚ) : P → ℚ
  | [] => 0
  | a::p => a + x * atRat x p

theorem atRat_eq (x : ℚ) (p : P) : (atRat x p : ℝ) = val x p := by
  induction p with
  | nil => simp [atRat,val]
  | cons a p ih => simp [atRat,val,ih]

def mean (p : P) := (atRat 1 (primitive p) - atRat (-1) (primitive p))/2

theorem mean_eq (p : P) :
    (∫ R, val (zed R) p ∂uniform) = (mean p : ℝ) := by
  let f := fun x => val x p
  let F := fun x => val x (primitive p)
  have h : Continuous f := cont _
  rw [avg_abs f h.measurable (continuous_integrable (h.comp zed_cont))
    (continuous_integrable (h.comp zed_cont.neg))]
  have dc (x : ℝ) : HasDerivAt (fun y => (F y - F (-y))/2) ((f x + f (-x))/2) x := by
    have w : HasDerivAt (fun y => F (-y)) (-f (-x)) x := by
      simpa [Function.comp_def,F,f] using
        (primitive_deriv p (-x)).comp x (hasDerivAt_id' x).neg
    rw [← sub_neg_eq_add]
    exact ((primitive_deriv p x).sub w).div_const 2
  have hi : Continuous (fun x => (f x + f (-x))/2) := (h.add (h.comp continuous_id.neg)).div_const _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dc x) (hi.intervalIntegrable 0 1)]
  simp [mean,F,atRat_eq]

def crossMean (n : ℕ) (p : P) :=
  cosine n * mean (Power.mul (Power.pow [1,0,-1] (n/2)) p)

theorem crossMean_eq (n : ℕ) (p : P) :
    (∫ R, east R ^ n * val (zed R) p ∂uniform) = (crossMean n p : ℝ) := by
  change moment n (fun z => val z p) = _
  rw [Ball.formula n (continuous_integrable ((cont _).comp zed_cont)),crossMean,
    Rat.cast_mul,← mean_eq]
  simp only [val_mul,val_pow]
  have eq (x : ℝ) : val x [1,0,-1] = 1-x^2 := by simp [val]; ring
  simp only [eq]

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
