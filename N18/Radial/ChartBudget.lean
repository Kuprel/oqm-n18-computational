import N18.Radial.ChartPayment

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Pay
open Fixed Ranked Finset

open Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers

variable (L : Layout)

variable {R : Type} [LinearOrder R] (S : L.Sites → Share R) (V : R → Bank.Axis → ℤ)

def spend (G : Interval) (m : L.Sites → ℤ) (p : L.Sites) :=
  max (m p * L.weight57 p) (numerator L S V p + (G.mul (nominalAt L p)).b * L.weight57 p)

def total (G : Interval) (m : L.Sites → ℤ) := ∑ p, spend L S V G m p

theorem convert_sum {I : Type} [Fintype I] (f : I → ℤ) :
    convertUnits (∑ i, f i) = ∑ i, convertUnits (f i) := by
  simp [convertUnits,Int.cast_sum,sum_div]

omit [LinearOrder R] in
theorem spend_ok {γ : ℝ} {G : Interval} (hg : G.Holds γ)
    (m : L.Sites → ℤ) (p : L.Sites) {a : ℝ}
    (h : a ≤ convertUnits (numerator L S V p)) :
    max (real (m p) * L.weight p) (a + γ * L.payload p) ≤ convertUnits (spend L S V G m p) := by
  rw [spend]
  apply max_le
  · rw [weight_eq,← convert_mul]
    exact convert_le (le_max_left _ _)
  · apply le_trans _ (convert_le (le_max_right _ _))
    rw [convert_add,convert_mul,target_weight,mul_comm (mass _),← mul_assoc]
    exact add_le_add h (mul_le_mul_of_nonneg_right (hg.mul (target_ok L p)).2
      (mass_pos (weight_pos L p)).le)

variable [Fintype R] (A : ArrayK) (q : ℤ) {r : ℝ} {ps : List Patch}

theorem budget (h : Matrix A r ps) {δ t γ : ℝ} (hq : δ ≤ mass q)
    (c : Controls L A q S V) {G : Interval} (hg : G.Holds γ) (hn : 0 ≤ γ)
    (m : L.Sites → ℤ) (hm : ∀ p, 0 ≤ m p)
    (fit : convertUnits (total L S V G m) ≤ 1 + γ*t) :
    Over L.columns L.payload t δ r ps (fun p => real (m p) * L.weight p) := by
  apply over_of_budget (a:=assigned L S c.good) (D:=moments L S)
    (z:=fun i => real (limit L A q i)) _ hn
  · refine ⟨system L h,charged L S h c.good hq,?_⟩
    apply le_trans _ fit
    rw [total,convert_sum]
    refine sum_le_sum fun p _ => spend_ok L S V hg m p ?_
    exact cost_ok L S V h c.nn
      (fun k a => (price_ok L A q S h k a).trans (real_le (c.bounds k a))) c.good p
  · exact fun p => mul_nonneg (real_zero.ge.trans (real_le (hm p))) (L.weights.positive p).le

end Chart.Pay
end
end N18.Interpolation.LabelLaw.Ball
