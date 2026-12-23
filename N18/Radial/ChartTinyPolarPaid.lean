import N18.Radial.ChartTinyValues
import N18.Radial.ChartTinyZero
import N18.Radial.ChartTinyHigh
import N18.Radial.ChartTinyWide

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole

theorem zero_int : Integrable zeroDemand tableLaw :=
  demand_integrable (p := 1/2) le_rfl (by norm_num) _
theorem high_int : Integrable highDemand tableLaw :=
  demand_integrable (p := 53/100) (by norm_num) le_rfl _
theorem wide_int : Integrable wideDemand tableLaw :=
  Bridge.needed_int (p := 107/200) (by norm_num) le_rfl _

theorem zero_meets {ps : List Patch} (hm : ps.all matchPair = true)
    (hp : ps.all Patch.check = true) {E : Set Frame} (he : Shape E) :
    meets 0 ps zeroDemand E :=
  certify_ok zero_endpoint Grid.base_test (base_ok ps) ⟨le_rfl,zero_le_one⟩ hm hp
    ((demand_covariant (p := 1/2) le_rfl (by norm_num)).meas _) zero_int he

theorem high_meets {E : Set Frame} (he : Shape E) : meets 1 highPairs highDemand E :=
  certify_ok high_endpoint Grid.inner_test (top_ok highPairs) top known_high
    ((Bool.and_eq_true _ _).mp high_check).1
    ((demand_covariant (p := 53/100) (by norm_num) le_rfl).meas _) high_int he

theorem wide_meets {E : Set Frame} (he : Shape E) : meets 1 outerPairs wideDemand E :=
  certify_ok wide_endpoint Grid.outer_test (top_ok outerPairs) top known_wide
    ((Bool.and_eq_true _ _).mp outer_check).1
    ((Bridge.needed_covariant (p := 107/200) (by norm_num) le_rfl).meas _) wide_int he

/-- A fixed northern selection and arbitrary three partner selections
can be transported across the entire polar bias interval. -/
theorem mix_meets {r : ℝ} {ps : List Patch} {E : Set Frame} {d g : Table → ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) (h₀ : meets 0 ps zeroDemand E) (h₁ : meets 1 ps g E)
    (hi : Integrable g tableLaw)
    (he : ∀ (R : Frame), Interior R → ∀ s b,
      d (tag s b R) = blend r (zeroDemand (tag s b R)) (g (tag s b R))) :
    meets r ps d E := by
  intro A ha hn
  have hv : coupled r ps (slices A) ≤ blend r
      (∫ x in A, zeroDemand x ∂tableLaw) (∫ x in A, g x ∂tableLaw) := by
    simpa [coupled,blend] using blend_mono hr (h₀ A ha hn) (h₁ A ha hn)
  refine hv.trans_eq ?_
  have eq : (∫ x in A, d x ∂tableLaw) =
      ∫ x in A, blend r (zeroDemand x) (g x) ∂tableLaw := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae Mesh.almost] with x hx
    exact he x.1.1 hx x.1.2 x.2
  rw [eq]
  unfold blend
  rw [integral_add (zero_int.const_mul _).integrableOn (hi.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul]

theorem inner_paid {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100)
    {E : Set Frame} (he : Shape E) : paid h hq top E := by
  refine paid_of_meets he.1 (mix_meets (parameter_bounds h hq)
    (zero_meets known_high ((Bool.and_eq_true _ _).mp high_check).1 he)
    (high_meets he) high_int ?_)
  intro R hR s b
  rw [inner_value h hq hR,zero_value hR,high_value hR]

theorem outer_paid {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 107/200)
    {E : Set Frame} (he : Shape E) : Bridge.paid h hq top E := by
  refine Bridge.paid_of_meets he.1 (mix_meets (Bridge.bounds h hq)
    (zero_meets known_wide ((Bool.and_eq_true _ _).mp outer_check).1 he)
    (wide_meets he) wide_int ?_)
  intro R hR s b
  rw [outer_value h hq hR,zero_value hR,wide_value hR]

end Pole

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
