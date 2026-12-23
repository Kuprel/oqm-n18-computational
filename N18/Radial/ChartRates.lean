import N18.Radial.ChartSymmetry

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Bank
open Ranked Phase N18.Interpolation.LabelLaw.Ball.Offers Finset

def north (U : Rates) (i j : Axis) := if j.1.val < 9 then U i j else 0
def south (U : Rates) (i j : Axis) := if j.1.val < 9 then 0 else U i j

def denom (k : Axis) : ℝ :=
  if k.1.val < 9 then min ((catalogue k.1).m / (19/200:ℝ)) 1 / (381/400) else 0

def equator (k : Axis) : ℝ := if k.1.val = 0 then 1 else 0

theorem partition (U : Rates) (i j : Axis) : north U i j + south U i j = U i j := by
  unfold north south
  split <;> simp

theorem dominate {U V : Rates} {X Y : Axis → ℝ} (h : ∀ k l, U k l ≤ V k l)
    (hx : ∀ k, 0 ≤ X k) (hy : ∀ k, 0 ≤ Y k) : applyRates U X Y ≤ applyRates V X Y :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (h k l) (hy l)) (hx k)

def residual (v : Axis → ℝ) (w : ℝ) := max 0 ((∑ k, denom k * v k) - w)

structure Bound (U : Rates) (rate base : Axis → ℝ) : Prop where
  nn : ∀ k l, 0 ≤ U k l
  fee : ∀ k, 0 ≤ rate k
  flat : ∀ k, 0 ≤ base k
  top : ∀ k l : Axis, l.1.val = 0 → U k l ≤ base k
  rest : ∀ k l : Axis, 0 < l.1.val → l.1.val < 9 → U k l ≤ rate k * denom l

variable {U : Rates} {rate base : Axis → ℝ}

theorem Bound.all (h : Bound U rate base) (i j : Axis) :
    north U i j ≤ rate i * denom j + base i * equator j := by
  by_cases e : j.1.val = 0
  · have f : j.1 = 0 := Fin.ext e
    have hz : denom j = 0 := by rw [denom,f]; norm_num [catalogue]
    rw [north,if_pos (by omega),hz,equator,if_pos e,mul_zero,zero_add,mul_one]
    exact h.top i j e
  · rw [north,equator,if_neg e,mul_zero,add_zero]
    split
    · exact h.rest i j (by omega) (by assumption)
    · rw [denom,if_neg (by assumption),mul_zero]

end Chart.Bank
end
end N18.Interpolation.LabelLaw.Ball
