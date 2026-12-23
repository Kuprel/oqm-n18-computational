import N18.Radial.ChartTinyZonal

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Real


namespace Ledger

/-- A capacity H on a height interval of length L whose price rises
linearly from P at the left endpoint. -/
structure Row where
  H : ℝ
  P : ℝ
  Q : ℝ
  L : ℝ

namespace Row
variable (T : Row)

def price (n : ℝ) := T.P + T.Q * n
def mass (n : ℝ) := T.H * n
def fee (n : ℝ) := (T.P + T.price n) * T.mass n
def excess (a : ℝ) := T.H * gain (a-T.P) T.Q T.L

structure Ordered (p : ℝ) : Prop where
  zero : 0 ≤ T.H
  start : p ≤ T.P
  slope : 0 ≤ T.Q
  width : 0 ≤ T.L

theorem none (a : ℝ) (h : a ≤ T.P) (hq : 0 ≤ T.Q) (hl : 0 ≤ T.L) :
    T.excess a = 0 := by
  have h₁ : a-T.P ≤ 0 := sub_nonpos.mpr h
  have h₂ : a-T.P-T.Q*T.L ≤ 0 := sub_nonpos.mpr (h₁.trans (mul_nonneg hq hl))
  simp [excess,gain,max_eq_left h₁,max_eq_left h₂]

theorem full (a : ℝ) (h : T.price T.L ≤ a) (hq : 0 ≤ T.Q) (hl : 0 ≤ T.L) :
    T.excess a = 2*a*T.mass T.L - T.fee T.L := by
  have h₂ : 0 ≤ a-T.P-T.Q*T.L := by unfold price at h; linarith only [h]
  have h₁ : 0 ≤ a-T.P := by linarith only [h₂,mul_nonneg hq hl]
  unfold excess gain fee price mass
  rw [max_eq_right h₁, max_eq_right h₂]
  split
  · rename_i e
    rw [e]
    ring
  · field_simp
    ring

theorem part (a : ℝ) (h : a < T.price T.L) (hq : 0 ≤ T.Q) (hl : 0 ≤ T.L) :
    ∃ n ∈ Icc 0 T.L, T.excess a = 2*a*T.mass n - T.fee n := by
  rcases le_or_gt a T.P with e|e
  · exact ⟨0,⟨le_rfl,hl⟩,by simp [T.none a e hq hl,mass,fee]⟩
  unfold price at h
  have g : 0 < T.Q := lt_of_le_of_ne hq (by intro t; rw [← t,zero_mul,add_zero] at h; exact e.not_ge h.le)
  refine ⟨(a-T.P)/T.Q,⟨div_nonneg (sub_nonneg.mpr e.le) hq,(div_le_iff₀ g).mpr ?_⟩,?_⟩
  · linarith only [h]
  unfold excess gain fee price mass
  rw [if_neg g.ne',max_eq_right (sub_nonneg.mpr e.le),
    max_eq_left (show a-T.P-T.Q*T.L ≤ 0 by linarith only [h])]
  field_simp
  ring

/-- Bernstein controls of the quadratic difference along a partial row. -/
theorem valid {m b r : ℝ}
    (h₀ : m^2 ≤ r*b)
    (h₁ : m*(m+T.mass T.L) ≤ r*(b+T.P*T.mass T.L))
    (h₂ : (m+T.mass T.L)^2 ≤ r*(b+T.fee T.L))
    {n : ℝ} (hn : n ∈ Icc 0 T.L) :
    (m+T.mass n)^2 ≤ r*(b+T.fee n) := by
  rcases hn.2.eq_or_lt with h|h
  · exact h ▸ h₂
  have hl := hn.1.trans_lt h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl)
  have h0 := mul_le_mul_of_nonneg_left h₀ (sq_nonneg (T.L-n))
  have h1 := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hn.1 (sub_nonneg.mpr hn.2))
  have h2 := mul_le_mul_of_nonneg_left h₂ (sq_nonneg n)
  unfold fee price mass at h2 ⊢
  unfold mass at h1
  linarith only [h0,h1,h2]

end Row
end Ledger

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
