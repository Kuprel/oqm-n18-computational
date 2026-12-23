import N18.Radial.ChartBalanceSign

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


def factor (s : Bool) (x : ℝ) := if s then x else roots x

def response (p : Ball.Data) (s b : Bool) (x z r : ℝ) :=
  sign b * (Three.ofData p s).eval x z r

def take (p q : Ball.Data) (s b : Bool) (d k z t x r : ℝ) :=
  (1-k) * response p s b x z r + k * (1+d*t) * response q s b x z r

variable {c z t x r : ℝ} (h : Project c z t x r) (hz : z ∈ Icc (0:ℝ) 1)
include h hz

theorem Project.extra {p : Ball.Data} (hp : p.Signs) :
    ∃ a : ℝ, 0 ≤ a ∧ (Three.ofData p false).eval x z r = roots x*a := by
  obtain ⟨a,ha,h₁⟩ := hp.plus x (abs_le.mp h.coord)
  obtain ⟨b,hb,h₂⟩ := hp.minus x (abs_le.mp h.coord)
  refine ⟨((1+z)*a+(1-z)*b)/2,?_,?_⟩
  · have := hz.1
    have := sub_nonneg.mpr hz.2
    positivity
  · simp only [Three.ofData,Bool.false_eq_true,if_false,Three.eval,Power.val,mul_zero,add_zero]
    linear_combination (1+z)/2*h₁ + (1-z)/2*h₂

theorem Project.factorizes {p : Ball.Data} (hp : p.Signs) (s : Bool) :
    ∃ a : ℝ, 0 ≤ a ∧ (Three.ofData p s).eval x z r = factor s x*a := by
  cases s
  · exact h.extra hz hp
  · exact h.ordinary hp

theorem Project.active {p q : Ball.Data} (hp : p.Signs) (hq : q.Signs)
    {d k : ℝ} (hd : d ∈ Icc (0:ℝ) 1) (hk : k ∈ Icc (0:ℝ) 1) {s b : Bool}
    (ha : 0 < take p q s b d k z t x r) : 0 < sign b * factor s x := by
  obtain ⟨u,hu,e⟩ := h.factorizes hz hp s
  obtain ⟨v,hv,f⟩ := h.factorizes hz hq s
  have g : 0 ≤ 1+d*t := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h.tilt).1 hd.1,hd.2]
  have e₁ : take p q s b d k z t x r = sign b * factor s x *((1-k)*u+k*(1+d*t)*v) := by
    rw [take,response,response,e,f]
    ring
  rw [e₁] at ha
  exact pos_of_mul_pos_left ha (add_nonneg (mul_nonneg (sub_nonneg.mpr hk.2) hu)
    (mul_nonneg (mul_nonneg hk.1 g) hv))

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
