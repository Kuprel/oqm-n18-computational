import N18.Radial.ChartQuery

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Pay
open Fixed Ranked Finset

open Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers

variable (L : Layout)

variable {R : Type} [Fintype R] [LinearOrder R] (A : ArrayK) (q : ℤ)
    (S : L.Sites → Share R)

def ask (b : Bool) (k : R) :=
  query A (limit L A q) (cumulative (allocation L S) b k)

def price (k : R) (a : Bank.Axis) :=
  up (ask L A q S true k a + ask L A q S false k a) 2

theorem average {x y : ℝ} {i j : ℤ} (h : x ≤ real i) (g : y ≤ real j) :
    (x+y)/2 ≤ real (up (i+j) 2) := by
  have m := le_up (i+j) (by decide : (0:ℤ)<2)
  rw [Int.cast_ofNat] at m
  apply le_trans (div_le_div_of_nonneg_right (add_le_add h g) (by norm_num : (0:ℝ) ≤ 2))
  rw [← real_add,real,real,div_div,div_le_div_iff₀
    (mul_pos unit_cast (by norm_num : (0:ℝ)<2)) unit_cast,mul_comm (Fixed.unit:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right m unit_cast.le

variable {r : ℝ} {ps : List Patch}

theorem ask_ok (h : Matrix A r ps) (b : Bool) (k : R) (a : Bank.Axis) :
    (system L h).query (Factors.running (moments L S) b k)
      (fun i => real (limit L A q i)) a ≤ real (ask L A q S b k a) := by
  have eq : Factors.running (moments L S) b k = fun i => mass (cumulative (allocation L S) b k i) :=
    funext (cumulative_ok _ b k)
  rw [eq]
  exact query_ok L h _ _ a

theorem price_ok (h : Matrix A r ps) (k : R) (a : Bank.Axis) :
    (system L h).prices (moments L S) (fun i => real (limit L A q i)) k a ≤
      real (price L A q S k a) :=
  average (ask_ok L A q S h true k a) (ask_ok L A q S h false k a)

end Chart.Pay
end
end N18.Interpolation.LabelLaw.Ball
