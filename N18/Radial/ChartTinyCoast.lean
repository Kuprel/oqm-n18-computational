import N18.Radial.ChartTinyNativeJoint

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole

open Wing (strong)
open Cap.FastCheck (bound_ok)
open Wing.FastCheck (allowed_ok)
variable {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200) (ht : t ∈ Icc (0:ℝ) 1)

theorem north (hp' : 53/100 ≤ p) : strong (Scenario.outer hp ht hq) := by
  let Q := Scenario.outer hp ht hq
  intro R hR
  have hf := North.outer_bound ht hR hp' hq
  change 3/4 * (Q.T.xi R + Q.T.c*Hats.height R) ≤ Q.f (northTag R)
  rw [show Q.f (northTag R) = surface Q.P.law Q.step Q.T.c Q.T.t true true
    (latitude R) (longitude R) from Q.price hR _ _]
  change 157/200 * max (2 * (Q.T.c*Hats.height R))
    (Q.T.c*Hats.height R + |North.beam Q.T.c Q.T.t R|) ≤ surface Q.P.law Q.step Q.T.c Q.T.t true true (latitude R) (longitude R) at hf
  rw [Cap.Sliver.beam] at hf
  refine le_trans ?_ hf
  have h0 := mul_nonneg Q.T.bias.1 (show 0 ≤ Hats.height R from abs_nonneg _)
  linarith only [h0,(Q.T.xi_range R).1,
    le_max_right (2 * (Q.T.c*Hats.height R)) (Q.T.c*Hats.height R + Q.T.xi R)]

theorem tilt_ok {T : Tilt} {r : ℝ} (hr : r ∈ Icc (0:ℝ) (7/1000))
    (he : 1-r^2/2 ≤ T.t) : Range T r := by
  refine ⟨hr,?_,?_⟩
  · nlinarith only [hr.1,he,T.tilt.1,T.s_sq,sq_nonneg (1-T.t)]
  nlinarith only [hr.1,hr.2,he]

theorem valid {L U : ℚ} {G : Guide} {Q : Scenario}
    (hs : Q.step = 7/100) (hc : Q.T.c ∈ Icc (L:ℝ) U)
    (hr : 0 < G.r ∧ G.r ≤ 7/1000)
    (hb : 1-(G.r:ℝ)^2/2 ≤ Q.T.t)
    (hf : 0 ≤ G.floor ∧ G.floor ≤ L)
    (hd : 0 ≤ G.discount ∧ G.discount ≤ 1-U)
    (hg : 0 ≤ G.low ∧ G.low*(107/100) ≤ 1-U/(7/100))
    (hi : 0 ≤ G.high ∧ 1-L/(7/100) ≤ G.high*(93/100)) :
    G.Valid Q := by
  have ha : (0:ℝ) ≤ G.discount := by exact_mod_cast hd.1
  have hu : (G.discount:ℝ) ≤ 1-(U:ℝ) := by simpa using
    (Rat.cast_le.mpr hd.2 : (G.discount:ℝ) ≤ ((1-U:ℚ):ℝ))
  refine ⟨tilt_ok ⟨by exact_mod_cast hr.1.le,?_⟩ hb,ha,hu.trans (sub_le_sub_left hc.2 _),hr.1,
    by exact_mod_cast hf.1,(Rat.cast_le.mpr hf.2).trans hc.1,?_⟩
  · simpa using (Rat.cast_le.mpr hr.2 : (G.r:ℝ) ≤ ((7/1000:ℚ):ℝ))
  intro a
  have hl : (G.low:ℝ)*((107:ℝ)/100) ≤ 1-(U:ℝ)/(7/100) := by
    simpa using (Rat.cast_le.mpr hg.2 : ((G.low*(107/100):ℚ):ℝ) ≤ ((1-U/(7/100):ℚ):ℝ))
  have hh : 1-(L:ℝ)/(7/100) ≤ (G.high:ℝ)*((93:ℝ)/100) := by
    simpa using (Rat.cast_le.mpr hi.2 : ((1-L/(7/100):ℚ):ℝ) ≤ ((G.high*(93/100):ℚ):ℝ))
  have hv : Q.T.den a ≤ 107/100 := by
    have v := mul_nonneg Q.T.bias.1 Q.T.tilt.1
    have u := mul_le_of_le_one_right Q.T.bias.1 Q.T.tilt.2
    cases a <;> simp only [Tilt.den,sign,Bool.false_eq_true,if_true,if_false] <;>
      linarith only [v,u,Q.T.bias.2]
  rw [Tilt.mix,hs]
  refine ⟨(le_div_iff₀ (Q.T.den_pos a)).mpr ?_,(div_le_iff₀ (Q.T.den_pos a)).mpr ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ G.low by exact_mod_cast hg.1),hl,hc.2]
  linarith only [mul_le_mul_of_nonneg_left (Q.T.den_low a)
    (show (0:ℝ) ≤ G.high by exact_mod_cast hi.1),hh,hc.1]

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


end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
