import N18.Radial.ChartBalanceConditions

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


namespace Context

theorem Passed.bound {C : Context} (h : C.Passed) (hp : C.p.Signs) (hq : C.q.Signs)
    (hd : (C.d:ℝ) ∈ Icc (0:ℝ) 1) {k z t x r y u : ℝ} (hk : k ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (C.low:ℝ) C.high) (hz' : z ∈ Icc (0:ℝ) 1)
    (hx : Project (C.d*k) z t x r) (hy : Project (C.d*k) z (-t) y u)
    (hw : x*(1+C.d*k*t)+y*(1-C.d*k*t) = 2*(C.d*k)*z) :
    (C.margin:ℝ) ≤ C.available k z -
      (max 0 (C.ask k z t x r)+max 0 (C.ask k z (-t) y u)) := by
  rw [le_sub_iff_add_le,add_comm (C.margin:ℝ)]
  rcases le_or_gt (C.ask k z t x r) 0 with l|l
  · rw [max_eq_left l,zero_add]
    rcases le_or_gt (C.ask k z (-t) y u) 0 with m|m
    · rw [max_eq_left m,zero_add]
      exact h.idle k hk z hz
    · rw [max_eq_right m.le]
      exact h.one k hk z hz _ _ _ hy (hy.active hz' hp hq hd hk m)
  rw [max_eq_right l.le]
  have a : C.positive x := hx.active hz' hp hq hd hk l
  rcases le_or_gt (C.ask k z (-t) y u) 0 with m|m
  · rw [max_eq_left m,add_zero]
    exact h.one k hk z hz _ _ _ hx a
  rw [max_eq_right m.le]
  exact h.sum hk hz hx hy hw a (hy.active hz' hp hq hd hk m)

end Context
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
