import N18.Radial.ChartMinimum

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


namespace Quadratic

def value (a b c t : ℤ) := a*t^2+b*t*unit+c*unit^2

def check (a b c l h : ℤ) :=
  decide (0 ≤ value a b c l ∧ 0 ≤ value a b c h ∧
    (a ≤ 0 ∨ 0 ≤ 2*a*l+b*unit ∨ 2*a*h+b*unit ≤ 0 ∨ b^2 ≤ 4*a*c))

theorem scaled (a b c t : ℤ) :
    (value a b c t:ℝ) = quadratic a b c (real t)*(unit:ℝ)^2 := by
  simp only [value,quadratic,real,Int.cast_add,Int.cast_mul,Int.cast_pow]
  have p := unit_cast
  field_simp

theorem sign (a b t : ℤ) :
    ((2*a*t+b*unit:ℤ):ℝ) = (2*a*real t+b)*(unit:ℝ) := by
  simp only [real,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  have p := unit_cast
  field_simp

theorem check_ok {a b c l h : ℤ} (q : check a b c l h = true)
    {x : ℝ} (hx : x ∈ Icc (real l) (real h)) : 0 ≤ quadratic a b c x := by
  obtain ⟨i,j,e⟩ := of_decide_eq_true q
  have left (t : ℤ) (w : 0 ≤ value a b c t) : 0 ≤ quadratic a b c (real t) := by
    have v : 0 ≤ (value a b c t:ℝ) := by exact_mod_cast w
    rw [scaled] at v
    exact nonneg_of_mul_nonneg_left v (pow_pos unit_cast _)
  apply minimum (left _ i) (left _ j) _ hx
  rcases e with e|e|e|e
  · exact .inl (by exact_mod_cast e)
  · have v : 0 ≤ ((2*a*l+b*unit:ℤ):ℝ) := by exact_mod_cast e
    rw [sign] at v
    exact .inr (.inl (nonneg_of_mul_nonneg_left v unit_cast))
  · have v : ((2*a*h+b*unit:ℤ):ℝ) ≤ 0 := by exact_mod_cast e
    rw [sign] at v
    exact .inr (.inr (.inl (nonpos_of_mul_nonpos_left v unit_cast)))
  · exact .inr (.inr (.inr (by exact_mod_cast e)))

end Quadratic
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
