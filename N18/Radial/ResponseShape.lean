import N18.Radial.PurePreparation
import N18.Radial.SteeredPair

namespace N18.Interpolation.LabelLaw
open MeasureTheory Set
open scoped Classical
noncomputable section

def bit (x : ℝ) : Bool := decide (0 ≤ x)

theorem bit_sign (x : ℝ) : x*sign (bit x) = |x| := by
  by_cases h : 0 ≤ x
  · simp [bit,sign,h,abs_of_nonneg h]
  · simp [bit,sign,h,abs_of_neg (lt_of_not_ge h)]

def roots (x : ℝ) := x*(x^2-(1/2:ℝ)^2)*(x^2-(37/40:ℝ)^2)

theorem projection_bound (w v : Direction) (U V : ℝ) :
    (w.z*U+(v.z-w.z*dot w v)*V)^2 ≤ U^2+(1-(dot w v)^2)*V^2 := by
  let s := 1-(dot w v)^2
  let t := v.z-w.z*dot w v
  have h := dot_bounds w v
  have hs : 0 ≤ s := by
    unfold s
    nlinarith only [h.1,h.2]
  have hg : s*w.z^2+t^2 ≤ s := by
    unfold s t
    linarith only [gram w v]
  change (w.z*U+t*V)^2 ≤ U^2+s*V^2
  rcases hs.eq_or_lt with e|e
  · have ht : t = 0 := by
      rw [← e] at hg
      nlinarith only [hg]
    rw [← e,ht,zero_mul,zero_mul,add_zero,add_zero,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      nlinarith only [w.unit, sq_nonneg w.x, sq_nonneg w.y])
  · have aux : 0 ≤ U^2+s*V^2 := by positivity
    apply (mul_le_mul_iff_right₀ e).mp
    linarith only [mul_le_mul_of_nonneg_right hg aux,sq_nonneg (t*U-s*w.z*V)]

/-- The four scalar signs needed from the polynomial checks. The
factorizations include their values at the five response roots. -/
structure Shape where
  K : ℝ → ℝ
  L : ℝ → ℝ
  R : ℝ → ℝ
  U : ℝ → ℝ
  V : ℝ → ℝ
  ρ : ℝ
  nonneg : 0 ≤ ρ
  plus : ∀ x ∈ Icc (-1:ℝ) 1, ∃ a, 0 ≤ a ∧ K x+L x = roots x*a
  minus : ∀ x ∈ Icc (-1:ℝ) 1, ∃ a, 0 ≤ a ∧ K x-L x = roots x*a
  radial : ∀ x ∈ Icc (-1:ℝ) 1, ∃ a, 0 ≤ a ∧ R x-ρ*x = x*a
  gap : ∀ x ∈ Icc (-1:ℝ) 1, (U x)^2+(1-x^2)*(V x)^2 ≤ (R x-ρ*x)^2

namespace Shape
variable (S : Shape)

def first (w v : Direction) :=
  let x := dot w v
  S.R x - (w.z*S.U x + (v.z-w.z*x)*S.V x)

def second (w v : Direction) :=
  S.K (dot w v) + v.z*S.L (dot w v)

theorem first_bound (w v : Direction) :
    S.ρ*|dot w v| ≤ S.first w v*sign (bit (dot w v)) := by
  let x := dot w v
  let y := w.z*S.U x+(v.z-w.z*x)*S.V x
  have hx : x ∈ Icc (-1:ℝ) 1 := dot_bounds w v
  obtain ⟨a,ha,eq⟩ := S.radial x hx
  have hl : y^2 ≤ (S.R x-S.ρ*x)^2 :=
    (projection_bound w v (S.U x) (S.V x)).trans (S.gap x hx)
  have h : 0 ≤ (S.R x-S.ρ*x)*sign (bit x) := by
    rw [eq,mul_right_comm,bit_sign]
    positivity
  have hb : y*sign (bit x) ≤ (S.R x-S.ρ*x)*sign (bit x) := by
    apply le_of_sq_le_sq _ h
    simpa only [mul_pow,sign_sq,mul_one] using hl
  change S.ρ*|x| ≤ (S.R x-y)*sign (bit x)
  rw [← bit_sign x]
  linarith only [hb]

theorem second_bound (w v : Direction) :
    0 ≤ S.second w v*sign (bit (roots (dot w v))) := by
  let x := dot w v
  obtain ⟨a,ha,h₁⟩ := S.plus x (dot_bounds w v)
  obtain ⟨d,hd,h₂⟩ := S.minus x (dot_bounds w v)
  have hx : 0 ≤ 1+v.z := by linarith only [v.z_bounds.1]
  have hy : 0 ≤ 1-v.z := sub_nonneg.mpr v.z_bounds.2
  have he : S.second w v = roots x*((1+v.z)*a+(1-v.z)*d)/2 := by
    change S.K x+v.z*S.L x = _
    linarith only [h₁,h₂,congrArg (v.z*·) h₁,congrArg (v.z*·) h₂]
  change 0 ≤ S.second w v*sign (bit (roots x))
  rw [he,div_mul_eq_mul_div,mul_right_comm,bit_sign]
  positivity

end Shape

end
end N18.Interpolation.LabelLaw
