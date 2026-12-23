import N18.Radial.ChartTinyLedger

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Real


namespace Ledger

/-- A monotone price schedule. The state is the end price, mass and
twice the integrated price of all rows already admitted. -/
def Admits (r : ℝ) : ℝ → ℝ → ℝ → List Row → Prop
  | _, m, b, [] => m^2 ≤ r*b
  | p, m, b, t::ts =>
      t.Ordered p ∧ m^2 ≤ r*b ∧ m*(m+t.mass t.L) ≤ r*(b+t.P*t.mass t.L) ∧
        Admits r (t.price t.L) (m+t.mass t.L) (b+t.fee t.L) ts

def value (ts : List Row) (a : ℝ) := (ts.map (fun t => t.excess a)).sum

namespace Admits
variable {r p m b : ℝ} {ts : List Row} (h : Admits r p m b ts)
include h

theorem start : m^2 ≤ r*b := by
  cases ts with
  | nil => exact h
  | cons t l => exact h.2.1

theorem zero {a : ℝ} (ha : a ≤ p) : value ts a = 0 := by
  induction ts generalizing p m b with
  | nil => rfl
  | cons t ts ih =>
    have h₀ := h.1
    have he := ha.trans h₀.start
    have ht : a ≤ t.price t.L := he.trans
      (le_add_of_nonneg_right (mul_nonneg h₀.slope h₀.width))
    simp only [value,List.map_cons,List.sum_cons,t.none a he h₀.slope h₀.width,zero_add]
    exact ih h.2.2.2 ht

theorem support (hr : 0 < r) (a : ℝ) : 2*a*m - b + value ts a ≤ r*a^2 := by
  have valid {x y : ℝ} (q : x^2 ≤ r*y) : 2*a*x-y ≤ r*a^2 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [sq_nonneg (x-r*a),q]
  induction ts generalizing p m b with
  | nil => simpa [value] using valid h.start
  | cons t ts ih =>
    obtain ⟨h₀,h₁,h₂,h₃⟩ := h
    rw [show value (t::ts) a = t.excess a + value ts a by simp [value]]
    rcases le_or_gt (t.price t.L) a with he|he
    · rw [t.full a he h₀.slope h₀.width]
      linarith only [ih h₃]
    · obtain ⟨n,hn,e⟩ := t.part a he h₀.slope h₀.width
      rw [h₃.zero he.le,e]
      linarith only [valid (t.valid h₁ h₂ h₃.start hn)]

end Admits

end Ledger

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
