import N18.Radial.ChartBalanceIdle

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


def combine (d m n r A B P Q : ℝ) :=
  (1-m)*(A-P) + m*B - (m-d^2*n)*Q - d*(m-n)*r*(A-P+Q) - d*n*r*B

theorem cleared (d k r t A B P Q : ℝ) (e : r*(1+d*k*t) = d*k+t) :
    combine d k (k*k) r A B P Q =
      (1-d*k*r)*((1-k)*A+k*B-((1-k)*P+k*(1+d*t)*Q)) := by
  rw [combine]
  linear_combination -d*k*Q*e

theorem denominator {d k r : ℝ} (hd : d ∈ Ico (0:ℝ) 1) (hk : k ∈ Icc (0:ℝ) 1)
    (hr : |r| ≤ 1) : 0 < 1-d*k*r ∧ 1-d*k*r ≤ 1+d := by
  have e : |d*k*r| ≤ d := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hd.1 hk.1)]
    exact (mul_le_of_le_one_right (mul_nonneg hd.1 hk.1) hr).trans
      (mul_le_of_le_one_right hd.1 hk.2)
  exact ⟨sub_pos.mpr ((abs_le.mp e).2.trans_lt hd.2),by linarith only [(abs_le.mp e).1]⟩

namespace Context

def polar (C : Context) (a b x z r : ℝ) :=
  combine C.d ((a+b)/2) (a*b) r (C.left.val z) (C.right.val z)
    (response C.p C.s C.b x z r) (response C.q C.s C.b x z r)

def target (C : Context) : ℚ := (1+C.d)*C.margin

theorem one_of_polar {C : Context} (hd : (C.d:ℝ) ∈ Ico (0:ℝ) 1)
    (hm : 0 ≤ C.margin)
    (h : ∀ k ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (C.low:ℝ) C.high,
      ∀ x r, |x| ≤ 1 → |r| ≤ 1 → gram x z r ≤ 0 → C.positive x →
      (C.target:ℝ) ≤ C.polar k k x z r) : C.One := by
  intro k hk z hz t x r g a
  have p := h k hk z hz x r g.coord g.axis g.bound a
  rw [polar,add_self_div_two,cleared _ _ _ _ _ _ _ _ g.rate,target,
    Rat.cast_mul,Rat.cast_add,Rat.cast_one] at p
  obtain ⟨l,m⟩ := denominator hd hk g.axis
  have q := (mul_le_mul_of_nonneg_right m (show (0:ℝ) ≤ C.margin by exact_mod_cast hm)).trans p
  have u : (C.margin:ℝ) ≤ C.available k z-C.ask k z t x r := (mul_le_mul_iff_right₀ l).mp q
  exact le_sub_iff_add_le'.mp u

end Context
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
