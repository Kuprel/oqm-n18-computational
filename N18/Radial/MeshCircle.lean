import N18.Radial.MeshSize
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real intervalIntegral

def traceCircle (f : ℝ → ℝ) (t : ℝ) := f (arccos (cos t))

theorem trace_periodic (f : ℝ → ℝ) : Function.Periodic (traceCircle f) (2 * π) := by
  intro t
  simp only [traceCircle,cos_periodic t]

theorem trace_average {f : ℝ → ℝ} (hc : Continuous f) :
    (∫ t in (0:ℝ)..2*π, traceCircle f t) = 2 * ∫ t in (0:ℝ)..π, f t := by
  have hi : Continuous (traceCircle f) := hc.comp (continuous_arccos.comp continuous_cos)
  have hl : (∫ t in (0:ℝ)..π, traceCircle f t) = ∫ t in (0:ℝ)..π, f t := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le pi_pos.le]
    intro t ht
    rw [traceCircle,arccos_cos ht.1 ht.2]
  have hr := integral_comp_sub_left (a := 0) (b := π) (traceCircle f) (2*π)
  have eq (t : ℝ) : traceCircle f (2*π-t) = traceCircle f t := by
    rw [traceCircle,traceCircle,cos_two_pi_sub]
  simp only [eq,sub_zero,show 2*π-π=π by ring] at hr
  rw [← integral_add_adjacent_intervals (hi.intervalIntegrable 0 π) (hi.intervalIntegrable π (2*π)),
    ← hr,hl,two_mul]

theorem planar {a b : ℝ} (h : a^2+b^2=1) : ∃ u : ℝ, cos u = a ∧ sin u = b := by
  have hc := cos_arccos (x:=a) (by nlinarith [sq_nonneg b]) (by nlinarith [sq_nonneg b])
  have hs : sin (arccos a) = |b| := by
    rw [sin_arccos,show 1-a^2=b^2 by linarith only [h],sqrt_sq_eq_abs]
  rcases le_total 0 b with hb|hb
  · exact ⟨_,hc,hs.trans (abs_of_nonneg hb)⟩
  · exact ⟨-arccos a,(cos_neg _).trans hc,by rw [sin_neg,hs,abs_of_nonpos hb,neg_neg]⟩

theorem average_coord {a b : ℝ} (h : a^2+b^2=1) {f : ℝ → ℝ} (hc : Continuous f) :
    (∫ t in (0:ℝ)..2*π, f (arccos (coord a b t))) = 2 * ∫ t in (0:ℝ)..π, f t := by
  obtain ⟨u,rfl,rfl⟩ := planar h
  have eq (t : ℝ) : f (arccos (coord (cos u) (sin u) t)) = traceCircle f (t-u) := by
    rw [traceCircle,cos_sub,coord]
  simp only [eq]
  rw [integral_comp_sub_right,show 2*π-u=0-u+2*π by ring,
    (trace_periodic f).intervalIntegral_add_eq _ 0,zero_add,trace_average hc]

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
