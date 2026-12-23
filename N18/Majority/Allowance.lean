import N18.Majority.Sharing

/-! # The three trace inequalities on a physical triple -/
noncomputable section
namespace N18.Majority
open Wheel
open Harmonic (Dir)

def firstSource (c s t u x χ θ : ℝ) := sourceAt c s t u (zLow x) (θ-χ)
def secondSource (c s t u x χ θ : ℝ) := sourceAt c s t u (zLow x) (θ+χ)
def thirdSource (c s t u x θ : ℝ) := sourceAt c s t u (zHigh x) θ

namespace Slice
variable {m n : ℕ} {a : Design m n} {c s t u x : ℝ}
  {o : Corridor a c s} (b : Slice a x) (w : Observation o t u) (q : CircleIx n × Offset n)

def i := b.pool w q fun r => units r.i
def j := b.pool w q fun r => units r.j
def k := b.pool w q fun r => units r.k

include b in
theorem low_pos : 0 ≤ zLow x := b.bottom ▸ b.e.u.lower b.e.p.low.nonneg b.e.q.low.nonneg
include b in
theorem high_pos : 0 ≤ zHigh x := b.top ▸ b.e.u.lower b.e.p.high.nonneg b.e.q.high.nonneg

variable [NeZero n]

theorem feasible :
    Feasible (firstSource c s t u x b.angle (actual q))
      (secondSource c s t u x b.angle (actual q)) (thirdSource c s t u x (actual q))
      (b.i w q) (b.j w q) (b.k w q) := by
  exact ⟨⟨b.pool_nn w q _ (fun _ => units_nn _),
      b.pool_le w q fun _ _ hw _ h l => (b.safe w hw h q l).i⟩,
    ⟨b.pool_nn w q _ (fun _ => units_nn _),
      b.pool_le w q fun _ _ hw _ h l => (b.safe w hw h q l).j⟩,
    ⟨b.pool_nn w q _ (fun _ => units_nn _),
      b.pool_le w q fun _ _ hw _ h l => (b.safe w hw h q l).k⟩⟩

theorem first_due :
    (firstSource c s t u x b.angle (actual q)).total ≤ b.pool w q Trace.one := by
  have hc := (c_bounds o.left.accurate o.right.accurate o.mix).1.1
  rw [source_quote (by exact mul_nonneg hc b.low_pos),b.expand]
  simp only [b.draw_one q _ _ (Or.inl rfl),b.draw_one q _ _ (Or.inr rfl)]
  exact w.latitude_upper (back_angle a.hn q b.roll) a.south b.left.low b.right.low
    b.e.link.first b.e.u b.bottom true

theorem second_due :
    (secondSource c s t u x b.angle (actual q)).total ≤ b.pool w q Trace.two := by
  have hc := (c_bounds o.left.accurate o.right.accurate o.mix).1.1
  rw [source_quote (by exact mul_nonneg hc b.low_pos),b.expand]
  simp only [b.draw_two q _ _ (Or.inl rfl),b.draw_two q _ _ (Or.inr rfl)]
  exact w.latitude_upper (forward_angle a.hn q b.roll) a.south b.left.low b.right.low
    b.e.link.first b.e.u b.bottom true

theorem third_due :
    (thirdSource c s t u x (actual q)).total ≤ b.pool w q Trace.three := by
  have hc := (c_bounds o.left.accurate o.right.accurate o.mix).1.1
  rw [source_quote (by exact mul_nonneg hc b.high_pos),b.expand]
  simp only [b.draw_three q _ _ (Or.inl rfl),b.draw_three q _ _ (Or.inr rfl)]
  exact w.latitude_upper (middle a.hn q) a.south b.left.high b.right.high
    b.e.link.last b.e.u b.top true

#print axioms feasible
#print axioms first_due
end Slice
end N18.Majority
