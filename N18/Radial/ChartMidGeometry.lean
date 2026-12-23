import N18.Radial.ChartMidRecords

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real

namespace Site

variable (w : Site)
def c := Mesh.rad w.bias
def t := Mesh.rad w.tilt
def d := endpoint w.outer
def r := w.c/w.d

theorem endpoints : 0 < w.d ∧ w.d ≤ 7/100 := by
  unfold d endpoint
  split <;> norm_num

variable {w}
theorem tilt_ok (h : w.Valid) : w.t ∈ Icc (0:ℝ) 1 := by
  have a : (w.tilt:ℝ) ≤ 1000000 := by exact_mod_cast h.2
  unfold t Mesh.rad
  exact ⟨by positivity, by linarith⟩

theorem ratio_ok (h : w.Valid) : w.r ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (w.interval h).1 w.endpoints.1.le,(div_le_one w.endpoints.1).mpr (w.interval h).2⟩

theorem unit (h : w.Valid) (a : Bool) :
    axial w.c w.t a ^ 2 + transverse w.c w.t a ^ 2 = 1 := by
  have h₁ : 0 ≤ w.c := (w.interval h).1
  have h₂ : w.c ≤ 7/100 := (w.interval h).2.trans w.endpoints.2
  let p := (1+w.c)/2
  have e : N18.bias p = w.c := by unfold N18.bias p; ring
  have hp : 1/2 ≤ p := by unfold p; linarith only [h₁]
  have hp' : p < 1 := by unfold p; linarith only [h₂]
  obtain ⟨hz,hx,hy⟩ := components hp hp' (tilt_ok h) a
  have k := (conditional hp hp' (Threshold.tilt w.t (tilt_ok h)) a).unit
  rw [hx,hy,hz,e] at k
  linarith only [k]

theorem axial_bound (h : w.Valid) (a : Bool) : |axial w.c w.t a| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
  linarith only [unit h a, sq_nonneg (transverse w.c w.t a)]

theorem coord_bound (h : w.Valid) (a : Bool) (x y : ℝ) :
    |coord w.c w.t a x y| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
  let u := axial w.c w.t a
  let v := transverse w.c w.t a
  have hu : u^2+v^2=1 := unit h a
  change (u*sin x + v*cos x*cos y)^2 ≤ 1^2
  have hc : (sin x)^2 + (cos x*cos y)^2 ≤ 1 := by
    linarith only [sin_sq_add_cos_sq x, sq_nonneg (cos x*sin y),
      congrArg (fun z => cos x^2*z) (sin_sq_add_cos_sq y)]
  rw [show (1:ℝ)^2 = 1 by norm_num]
  calc
    _ ≤ (u^2+v^2)*(sin x ^2+(cos x*cos y)^2) := by
      linarith only [sq_nonneg (u*cos x*cos y-v*sin x)]
    _ ≤ 1 := by rw [hu,one_mul]; exact hc

end Site

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
