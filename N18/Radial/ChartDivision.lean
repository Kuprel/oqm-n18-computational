import N18.Radial.ChartMultiply

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Interval

def quo (X : Interval) (n : ℤ) : Interval := ⟨down X.a n,up X.b n⟩

def inv (X : Interval) : Interval := ⟨down (unit*unit) X.b,up (unit*unit) X.a⟩

def divide (X Y : Interval) := X.mul Y.inv

def times (n : ℤ) (X : Interval) : Interval := ⟨min (n*X.a) (n*X.b),max (n*X.a) (n*X.b)⟩

variable {x y : ℝ} {X Y : Interval}

theorem Holds.times (h : X.Holds x) (n : ℤ) : (Interval.times n X).Holds (n*x) := by
  apply vary h
  · rw [← real_scale]
    exact ⟨real_le (min_le_left _ _),real_le (le_max_left _ _)⟩
  · rw [← real_scale]
    exact ⟨real_le (min_le_right _ _),real_le (le_max_right _ _)⟩

theorem Holds.quo (h : X.Holds x) {n : ℤ} (hn : 0 < n) :
    (X.quo n).Holds (x/n) := by
  have u := unit_cast
  have d := (Int.cast_pos (R:=ℝ)).mpr hn
  have a := down_le X.a hn
  have b := le_up X.b hn
  have l := (div_le_iff₀ u).mp h.1
  have r := (le_div_iff₀ u).mp h.2
  exact ⟨(div_le_div_iff₀ u d).mpr (a.trans l),(div_le_div_iff₀ d u).mpr (r.trans b)⟩

theorem Holds.inv (h : X.Holds x) (hX : 0 < X.a) :
    X.inv.Holds (x⁻¹) := by
  have u := unit_cast
  have a : (0:ℝ) < X.a := by exact_mod_cast hX
  have hx := (div_pos a u).trans_le h.1
  have l := (div_le_iff₀ u).mp h.1
  have r := (le_div_iff₀ u).mp h.2
  have b := (mul_pos hx u).trans_le r
  have bl : 0 < X.b := by exact_mod_cast b
  have low := down_le (unit*unit) bl
  have high := le_up (unit*unit) hX
  rw [Int.cast_mul] at low high
  have e := (div_le_div_iff₀ u b).mpr low
  have f := (div_le_div_iff₀ a u).mpr high
  refine ⟨e.trans ?_,le_trans ?_ f⟩
  · rw [le_inv_comm₀ (div_pos u b) hx,inv_div]
    exact h.2
  · rw [inv_le_comm₀ hx (div_pos u a),inv_div]
    exact h.1

theorem Holds.divide (h : X.Holds x) (g : Y.Holds y) (hY : 0 < Y.a) :
    (X.divide Y).Holds (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul (g.inv hY)

end Chart.Fixed.Interval
end
end N18.Interpolation.LabelLaw.Ball
