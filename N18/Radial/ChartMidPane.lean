import N18.Radial.ChartMidChartLaw

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Mesh Real

/-- Rectangles are closed on their upper edges and open on the lower ones. -/
structure Pane where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Pane

structure Good (P : Pane) : Prop where
  low : 0 ≤ P.a
  rise : P.a < P.b
  high : P.b ≤ π/2
  start : 0 ≤ P.c
  run : P.c < P.d
  stop : P.d ≤ π

variable (P : Pane)

def box := Ioc (sin P.a) (sin P.b) ×ˢ Ioc P.c P.d
def region := chart ⁻¹' P.box
def area := (P.b-P.a)*(P.d-P.c)/π

theorem measurable : MeasurableSet P.region :=
  chart_meas (measurableSet_Ioc.prod measurableSet_Ioc)

variable {P}

theorem Good.lat (h : P.Good) : Latitude P.a P.b :=
  ⟨h.low,h.rise.le,h.high⟩

theorem Good.area (h : P.Good) : 0 < P.area :=
  div_pos (mul_pos (sub_pos.mpr h.rise) (sub_pos.mpr h.run)) pi_pos

theorem Good.inside (h : P.Good) :
    P.box ⊆ Icc (0:ℝ) 1 ×ˢ Ioc 0 π := by
  have ha := sin_nonneg_of_nonneg_of_le_pi h.low (by linarith [h.rise,h.high,pi_pos])
  exact fun _ hz => ⟨⟨ha.trans hz.1.1.le,hz.1.2.trans (sin_le_one _)⟩,
    ⟨h.start.trans_lt hz.2.1,hz.2.2.trans h.stop⟩⟩

theorem Good.chart (h : P.Good) :
    (ENNReal.ofReal π) • ((uniform.restrict P.region).map Mid.chart) =
      (((volume : Measure ℝ).prod volume).restrict P.box) := by
  have hm : MeasurableSet P.box := measurableSet_Ioc.prod measurableSet_Ioc
  rw [region,← Measure.restrict_map chart_meas hm,← Measure.restrict_smul,chart_law,
    Measure.prod_restrict,Measure.restrict_restrict_of_subset h.inside]

theorem Good.integral (h : P.Good) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    π * (∫ R in P.region, f (Mid.chart R) ∂uniform) =
      ∫ z in Ioc (sin P.a) (sin P.b), ∫ u in Ioc P.c P.d, f (z,u) := by
  have hi : IntegrableOn f P.box ((volume : Measure ℝ).prod volume) :=
    (hf.continuousOn.integrableOn_compact
      (K:=Icc (sin P.a) (sin P.b) ×ˢ Icc P.c P.d)
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [← setIntegral_prod f hi]
  change _ = ∫ z in P.box, f z ∂(volume : Measure ℝ).prod volume
  rw [← h.chart,integral_smul_measure,
    ENNReal.toReal_ofReal pi_pos.le,smul_eq_mul,
    integral_map chart_meas.aemeasurable hf.aestronglyMeasurable]

end Pane

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
