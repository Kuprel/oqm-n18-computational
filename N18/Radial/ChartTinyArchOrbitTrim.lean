import N18.Radial.ChartTinyArchOrbitLink

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Orbit
open Pole Finset 


open Threshold

theorem averaged_nn {K : Bank.Rates} (h : ∀ i j, 0 ≤ K i j) (i j : Axis) :
    0 ≤ averaged K i j := by
  unfold averaged adjust share
  exact add_nonneg (div_nonneg (add_nonneg (h _ _) (h _ _)) (by norm_num))
    (by positivity)

theorem quadratic_le {ps : List Patch} {r : ℝ} {K : Bank.Rates}
    (hn : ∀ i j, 0 ≤ Bank.both r ps i j)
    (hs : ∀ i j, K i j = K j i) (hu : ∀ i j, averaged (Bank.both r ps) i j ≤ K i j)
    (A : Set Table) :
    quadratic (Bank.both r ps) (masses A) ≤ quadratic K (masses A) := by
  have e (i j) : Bank.both r ps i j = Bank.both r ps j i := add_comm _ _
  have hk (i j) := (averaged_nn hn i j).trans (hu i j)
  have h := link_kernel mark_nn mark_meas mark_int hn e
  have k := link_kernel mark_nn mark_meas mark_int hk hs
  unfold masses
  rw [← link_cross mark_int h A,← link_cross mark_int k A]
  exact integral_mono h.integrable.integrableOn k.integrable.integrableOn fun z =>
    (link_le r ps z.1 z.2).trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hu i j) (mark_nn i z.1)) (mark_nn j z.2))

theorem by_trim {ps : List Patch} {r : ℝ} {d : Table → ℝ} {K : Bank.Rates}
    (hp : ps.all matchPair = true) (hr : r ∈ Icc (0:ℝ) 1)
    (hc : ps.all Patch.check = true)
    (hs : ∀ i j, K i j = K j i) (hu : ∀ i j, averaged (Bank.both r ps) i j ≤ K i j)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (test : ∀ A, Obstruction K d A → False)
    {E : Set Frame} (he : Shape E) : meets r ps d E := by
  intro A ha ha'
  by_contra! h
  have hn := Bank.both_nn hr hc
  have hk (i j) := (averaged_nn hn i j).trans (hu i j)
  have cm : quadratic (Bank.both r ps) (masses A) ≤ quadratic K (masses A) :=
    quadratic_le hn hs hu A
  rw [quadratic_eq hp r ha] at cm
  obtain ⟨B,hb,hb',bad,act⟩ := trim_bad mark_nn mark_meas mark_int hk hs hd hi ha
    ((mul_lt_mul_of_pos_left h (show (0:ℝ) < 2 by norm_num)).trans_le cm)
  have sub : northTag ⁻¹' B ⊆ E := ha' ▸ Set.preimage_mono (f := northTag) hb
  refine test B ⟨hb',?_,(measureReal_mono sub).trans he.2.2,bad,act⟩
  exact (setIntegral_mono_set NorthSize.weight_int.integrableOn
    (ae_of_all _ NorthSize.weight_nn) (ae_of_all _ fun _ h => sub h)).trans he.2.1

theorem by_trim_inner {p t : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100)
    (ht : t ∈ Icc (0:ℝ) 1) {K : Bank.Rates}
    (hs : ∀ i j, K i j = K j i) (hu : ∀ i j, averaged (Bank.both (interpolation p) highPairs) i j ≤ K i j)
    (test : ∀ A, Obstruction K (required h hq (tilt t ht)) A → False)
    {E : Set Frame} (he : Shape E) : paid h hq ht E :=
  paid_of_meets he.1 (by_trim known_high (parameter_bounds h hq)
    ((Bool.and_eq_true _ _).mp high_check).1 hs hu
    ((demand_covariant h hq).meas _) (demand_integrable h hq _) test he)

theorem by_trim_outer {p t : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 107/200)
    (ht : t ∈ Icc (0:ℝ) 1) {K : Bank.Rates}
    (hs : ∀ i j, K i j = K j i) (hu : ∀ i j, averaged (Bank.both (Bridge.t p) outerPairs) i j ≤ K i j)
    (test : ∀ A, Obstruction K (Bridge.needed h hq (tilt t ht)) A → False)
    {E : Set Frame} (he : Shape E) : Bridge.paid h hq ht E :=
  Bridge.paid_of_meets he.1 (by_trim known_wide (Bridge.bounds h hq)
    ((Bool.and_eq_true _ _).mp outer_check).1 hs hu
    ((Bridge.needed_covariant h hq).meas _) (Bridge.needed_int h hq _) test he)



end Arch.Orbit


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
