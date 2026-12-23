import N18.Radial.ChartMidPane
import N18.Radial.ChartMidJacobian

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Mesh Real

namespace Pane

variable (P : Pane)
def x := (P.a+P.b)/2
def y := (P.c+P.d)/2
def u := (P.b-P.a)/2
def v := (P.d-P.c)/2
def density (f : ℝ → ℝ → ℝ) (x y : ℝ) := f x y * cos x

def expectation (f : ℝ → ℝ → ℝ) :=
  Rule.mean (fun x => Rule.mean (f x) P.y P.v) P.x P.u

theorem average (f : ℝ → ℝ → ℝ) :
    P.expectation f =
      (∫ x in P.a..P.b, ∫ y in P.c..P.d, f x y)/(P.d-P.c)/(P.b-P.a) := by
  simp only [expectation,Rule.mean,
    show P.y-P.v = P.c by unfold y v; ring,
    show P.y+P.v = P.d by unfold y v; ring,
    show P.x-P.u = P.a by unfold x u; ring,
    show P.x+P.u = P.b by unfold x u; ring,
    show 2*P.v = P.d-P.c by unfold v; ring,
    show 2*P.u = P.b-P.a by unfold u; ring,
    intervalIntegral.integral_div]

variable {P}
theorem Good.u (h : P.Good) : 0 < P.u := half_pos (sub_pos.mpr h.rise)
theorem Good.v (h : P.Good) : 0 < P.v := half_pos (sub_pos.mpr h.run)

theorem Good.volume (h : P.Good) {f : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry) :
    (∫ R in P.region, f (latitude R) (longitude R) ∂uniform) =
      P.area * P.expectation (density f) := by
  have hg : Continuous (fun p : ℝ × ℝ => f (arcsin p.1) p.2) :=
    hf.comp ((continuous_arcsin.comp continuous_fst).prodMk continuous_snd)
  have q := h.integral hg
  have hi : Continuous (fun x => ∫ y in P.c..P.d, f x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf P.c P.d
  have e := arc_mean h.lat hi
  have ha := sin_nonneg_of_nonneg_of_le_pi h.low (by linarith [h.rise,h.high,pi_pos])
  rw [interval_mean ha (sin_le_one _)] at e
  simp only [← intervalIntegral.integral_of_le h.run.le] at q
  rw [e] at q
  rw [average,Pane.area]
  simp only [density,intervalIntegral.integral_mul_const]
  have ht := sub_pos.mpr h.rise
  have hs := sub_pos.mpr h.run
  field_simp
  rw [mul_comm]
  exact q

end Pane

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
