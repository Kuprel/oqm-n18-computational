import N18.Radial.ChartTinySliverCheck
import N18.Radial.ChartNorthFloor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole

namespace Sliver
open FastCheck

variable {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1)

theorem beam (T : Tilt) (R : Frame) :
    |North.beam T.c T.t R| = T.xi R := by
  rw [show North.beam T.c T.t R = T.e R * T.xi R from T.axis_eq R,abs_mul,unit_abs (T.e_sq R),
    one_mul,abs_of_nonneg (T.xi_range R).1]

theorem north : strong (Scenario.inner hp ht hq) := by
  let Q := Scenario.inner hp ht hq
  intro R hR
  have hf := North.inner_bound ht hR hp hq
  change 1/3 * (Q.T.xi R + Q.T.c*Hats.height R) ≤ Q.f (northTag R)
  rw [show Q.f (northTag R) = surface Q.P.law Q.step Q.T.c Q.T.t true true
    (latitude R) (longitude R) from Q.price hR _ _]
  change 19/25 * max (2 * (Q.T.c*Hats.height R))
    (Q.T.c*Hats.height R + |North.beam Q.T.c Q.T.t R|) ≤ surface Q.P.law Q.step Q.T.c Q.T.t true true (latitude R) (longitude R) at hf
  rw [beam] at hf
  refine le_trans ?_ hf
  have h0 := mul_nonneg Q.T.bias.1 (show 0 ≤ Hats.height R from abs_nonneg _)
  change 1/3 * (Q.T.xi R + Q.T.c*Hats.height R) ≤ _
  linarith only [h0,(Q.T.xi_range R).1,
    le_max_right (2 * (Q.T.c*Hats.height R)) (Q.T.c*Hats.height R + Q.T.xi R)]

theorem guide (hc : bias p ≤ 1/500000) (hu : 199999999/200000000 ≤ t) :
    setup.G.Valid (Scenario.inner hp ht hq) := by
  let T := (Scenario.inner hp ht hq).T
  change T.c ≤ 1/500000 at hc
  refine ⟨hu,by norm_num [setup],?_,?_⟩
  · change (((499999/500000:ℚ):ℝ)) ≤ 1-T.c
    push_cast
    linarith only [hc]
  intro a
  change T.mix a (3/50) ∈ Icc ((999964/1000000:ℚ):ℝ) ((1:ℚ):ℝ)
  push_cast
  refine ⟨?_,(T.mix_range a (by norm_num) (by norm_num) (by linarith only [hc])).2⟩
  rw [Tilt.mix,le_div_iff₀ (T.den_pos a)]
  have gh : T.den a ≤ 1 + T.c := by
    have v := mul_nonneg T.bias.1 T.tilt.1
    have u := mul_le_of_le_one_right T.bias.1 T.tilt.2
    cases a <;> simp only [Tilt.den,sign,Bool.false_eq_true,if_true,if_false] <;>
      linarith only [v,u,T.bias.1]
  linarith only [hc,gh]

theorem exclude {Q : Scenario} {l u : ℚ} {J : Job} {ps : List Patch} {r : ℝ}
    (h : FastCheck.evaluate Q.P.data ps l u J = true)
    (g : J.G.Valid Q) (h₀ : strong Q) (hm : Measurable Q.f)
    (hr : r ∈ Icc (l:ℝ) u) (hk : ∀ i j, 0 ≤ Bank.both r ps i j) :
    ∃ K : Rates, (∀ i j, K i j = K j i) ∧ (∀ i j, Bank.both r ps i j ≤ K i j) ∧
      ∀ A, Obstruction K Q.f A → False := by
  obtain ⟨ok,hv⟩ := FastCheck.checked h
  obtain ⟨hs,hk',hb⟩ := allowed_ok ok
  have hn (i j : Axis) := (hk i j).trans (bound_ok ps hr i j)
  exact ⟨_,hs,bound_ok ps hr,fun _ ha => close (Q := Q) hv g h₀ hm hn hs hk' hb
    (fun _ _ => rfl) ha⟩

theorem paid_of (hc : bias p ≤ 1/500000) (hu : 199999999/200000000 ≤ t)
    (h : FastCheck.evaluate Records.high highPairs 0 (1/30000) setup = true)
    {E : Set Frame} (he : Shape E) : paid hp hq ht E := by
  have hr : interpolation p ∈ Icc ((0:ℚ):ℝ) ((1/30000:ℚ):ℝ) := by
    unfold bias at hc
    rw [interpolation]; push_cast
    constructor <;> linarith only [hp,hc]
  obtain ⟨K,hs,hb,test⟩ := exclude (Q := Scenario.inner hp ht hq)
    (ps := highPairs) (J := setup) h (guide hp hq ht hc hu) (north hp hq ht)
    ((demand_covariant hp hq).meas _) hr (Bank.both_nn (parameter_bounds hp hq)
      ((Bool.and_eq_true _ _).mp high_check).1)
  exact by_trim_inner hp hq ht hs hb test he

theorem inner_paid (hc : bias p ≤ 1/500000) (hu : 199999999/200000000 ≤ t)
    {E : Set Frame} (he : Shape E) : paid hp hq ht E :=
  paid_of hp hq ht hc hu checked he

end Sliver

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
