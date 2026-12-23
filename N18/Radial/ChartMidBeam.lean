import N18.Radial.ChartMidLeaf

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Real

theorem capture_near {n : ℤ} {x : ℝ} (h : Fixed.Circle.captures n 1 x) : Near n x 1 := by
  change (n:ℝ)-(1:ℤ) ≤ x*MidCalc.unit ∧ x*MidCalc.unit ≤ (n:ℝ)+(1:ℤ) at h
  rw [Int.cast_one] at h
  rw [Near,real,tick,one_mul,abs_le]
  have u := unit_cast
  constructor <;> field_simp <;> linarith only [h.1,h.2]

theorem zero_near : Near 0 0 1 := by simpa using (Near.exact 0).mono (show (0:ℝ) ≤ 1 by norm_num)

def division (a b : ℤ) (j n : ℕ) :=
  let t := (j:ℚ)/n
  Fixed.Circle.round ((1-t)*Fixed.Circle.val a+t*Fixed.Circle.val b)

theorem division_near {a b : ℤ} {x y : ℝ} {j n : ℕ}
    (h : Near a x 1) (k : Near b y 1) (hn : 0 < n) (hj : j ≤ n) :
    Near (division a b j n) (blend ((j:ℝ)/n) x y) 2 := by
  have r : (j:ℚ)/n ∈ Icc (0:ℚ) 1 := ⟨by positivity,
    (div_le_one (by positivity : (0:ℚ)<n)).mpr (by exact_mod_cast hj)⟩
  have t := blend_near h k r
  push_cast at t
  exact t.mono (by norm_num)

def aim (j : ℕ) := (j:ℝ)*π/4096

def beam (j : ℕ) := (circular (division 0 Fixed.Circle.pi57 j 4096)).cos

theorem aim_mem {j : ℕ} (hj : j ≤ 4096) : aim j ∈ Icc (0:ℝ) π := by
  unfold aim
  have u : (j:ℝ) ≤ 4096 := by exact_mod_cast hj
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_right u pi_pos.le]⟩

theorem beam_near {j : ℕ} (hj : j ≤ 4096) : Near (beam j) (cos (aim j)) 4 := by
  have e := division_near zero_near (capture_near Fixed.Circle.pi_ok) (by decide) hj
  rw [show blend ((j:ℝ)/(4096:ℕ)) 0 π = aim j by norm_num [blend,aim]; ring] at e
  exact (circular_ok e (aim_mem hj) (by norm_num)).1.mono (by norm_num)

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
