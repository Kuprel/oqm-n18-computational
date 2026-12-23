import N18.Radial.ChartBalanceLines

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


structure Context where
  p : Ball.Data
  q : Ball.Data
  s : Bool
  b : Bool
  d : ℚ
  low : ℚ
  high : ℚ
  left : Line
  right : Line
  margin : ℚ

namespace Context
variable (C : Context)

def ask (k z t x r : ℝ) := take C.p C.q C.s C.b C.d k z t x r
def available (k z : ℝ) := income C.left C.right k z
def positive (x : ℝ) := 0 < sign C.b * factor C.s x

def Idle :=
  ∀ k ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (C.low:ℝ) C.high, (C.margin:ℝ) ≤ C.available k z

def One :=
  ∀ k ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (C.low:ℝ) C.high, ∀ t x r,
    Project (C.d*k) z t x r → C.positive x →
    C.ask k z t x r + C.margin ≤ C.available k z

def Two :=
  ∀ k ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (C.low:ℝ) C.high, ∀ t x r y u,
    Project (C.d*k) z t x r → Project (C.d*k) z (-t) y u →
    C.positive x → C.positive y → y ≤ x →
    x*(1+C.d*k*t)+y*(1-C.d*k*t) = 2*(C.d*k)*z →
    C.ask k z t x r + C.ask k z (-t) y u + C.margin ≤ C.available k z

structure Passed : Prop where
  idle : C.Idle
  one : C.One
  two : C.Two

variable {C} {k z t x r y u : ℝ} (h : C.Passed) (hk : k ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (C.low:ℝ) C.high)
    (hx : Project (C.d*k) z t x r) (hy : Project (C.d*k) z (-t) y u)
    (hw : x*(1+C.d*k*t)+y*(1-C.d*k*t) = 2*(C.d*k)*z)
include h hk hz hx hy hw

theorem Passed.sum (px : C.positive x) (py : C.positive y) :
    C.ask k z t x r + C.ask k z (-t) y u + C.margin ≤ C.available k z := by
  rcases le_total y x with e|e
  · exact h.two k hk z hz t x r y u hx hy px py e hw
  have l := h.two k hk z hz (-t) y u x r hy (by rw [neg_neg]; exact hx) py px e
    (by linarith only [hw])
  rwa [neg_neg,add_comm (C.ask _ _ _ y u)] at l

end Context
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
