import N18.Radial.ChartProduct

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart
open Mesh Finset

theorem sharp {g : ℝ → ℝ} {K x : ℝ} (h : Chord.Support g K 0 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    g x ≤ blend x (g 0) (g 1) + K/2*x*(1-x) := by
  have hn := sub_nonneg.mpr hx.2
  obtain ⟨f,d,e,hf,fa,fb,hc,hd⟩ := h x hx
  have cv := (Chord.corrected hc hd).2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) hn hx.1 (by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at cv
  rw [hf,blend]
  linarith only [cv,mul_le_mul_of_nonneg_left fa hn,mul_le_mul_of_nonneg_left fb hx.1]

namespace Box
variable {I : Type} [Fintype I]

def cube (I : Type) := Icc (0 : I → ℝ) 1

def line (x y : I → ℝ) (r : ℝ) := (1-r) • x + r • y

def cost (D x y : I → ℝ) := ∑ i, D i * (y i - x i)^2

omit [Fintype I] in
theorem line_left (x y : I → ℝ) : line x y 0 = x := by simp [line]
omit [Fintype I] in
theorem line_right (x y : I → ℝ) : line x y 1 = y := by simp [line]

omit [Fintype I] in
theorem in_cube {x y : I → ℝ} (h : x ∈ cube I) (h' : y ∈ cube I)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : line x y t ∈ cube I :=
  convex_Icc (𝕜 := ℝ) (0:I → ℝ) 1 h h' (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem cost_line (D x y v : I → ℝ) (t : ℝ) :
    cost D v (line x y t) = blend t (cost D v x) (cost D v y) - cost D x y*t*(1-t) := by
  simp only [cost,line,Pi.add_apply,Pi.smul_apply,smul_eq_mul,blend,mul_sum,sum_mul,
    ← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem cost_bounds {D x y : I → ℝ} (hd : ∀ i, 0 ≤ D i)
    (hx : x ∈ cube I) (hy : y ∈ cube I) : cost D x y ∈ Icc 0 (∑ i, D i) := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _),sum_le_sum fun i _ => ?_⟩
  apply mul_le_of_le_one_right (hd i)
  have h : |y i-x i| ≤ 1 := abs_le.mpr ⟨by linarith only [show 0 ≤ y i from hy.1 i,show x i ≤ 1 from hx.2 i],
    by linarith only [show y i ≤ 1 from hy.2 i,show 0 ≤ x i from hx.1 i]⟩
  simpa using pow_le_pow_left₀ (abs_nonneg _) h 2

end Box
end Chart
end
end N18.Interpolation.LabelLaw.Ball
