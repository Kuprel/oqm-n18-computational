import N18.Radial.ChartMidStrip

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Mesh Real

def chart (R : Frame) : ℝ × ℝ := (Hats.height R,longitude R)

theorem chart_meas : Measurable chart :=
  Hats.height_cont.measurable.prodMk longitude_meas

theorem chart_rect {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    uniform.real (chart ⁻¹' (s ×ˢ t)) =
      (volume.restrict (Icc (0:ℝ) 1)).real s * ((volume.restrict (Ioc 0 π)).real t / π) := by
  let b (s : Set ℝ) := s.indicator (fun _ => (1:ℝ))
  have h (s : Set ℝ) (x : ℝ) : |b s x| ≤ 1 := by
    by_cases e : x ∈ s <;> simp [b,e]
  have hi := Bounded.independent (g:=b s) (f:=b t) (measurable_const.indicator hs)
    (measurable_const.indicator ht) (fun x _ => h _ _) (fun x _ => h _ _)
  have e : (fun R => b s (Hats.height R)*b t (longitude R)) =
      (chart ⁻¹' (s ×ˢ t)).indicator (fun _ => (1:ℝ)) := by
    funext R
    by_cases hp : Hats.height R ∈ s <;> by_cases hq : longitude R ∈ t <;>
      simp [b,chart,indicator,hp,hq]
  rw [e,intervalIntegral.integral_of_le pi_pos.le] at hi
  simpa only [b,integral_indicator hs,integral_indicator ht,
    integral_indicator (chart_meas (hs.prod ht)),setIntegral_const,smul_eq_mul,mul_one] using hi

theorem chart_law :
    (ENNReal.ofReal π) • uniform.map chart =
      (volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Ioc 0 π)) := by
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply chart_meas (hs.prod ht)]
  apply (ENNReal.toReal_eq_toReal_iff' _ _).mp
  · rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal pi_pos.le]
    have h := chart_rect hs ht
    unfold Measure.real at h
    rw [h]
    field_simp
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  · exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
