import N18.Radial.ChartTinyReflect

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


theorem reflect_band (S : Strip) (hs : Cap.complete S) (l u : ℝ)
    {H : ℝ × ℝ → ℝ} (hm : Measurable H)
    (h : Integrable (fun R => H (rect S.D R)) uniform)
    (h' : Integrable (fun R => H ((rect S.D R).1,1-S.angle R)) uniform) :
    (∫ R in S.band l u, H (rect S.D R) ∂uniform) =
      ∫ R in S.band l u, H ((rect S.D R).1,1-S.angle R) ∂uniform := by
  let U := {p : ℝ × ℝ | S.σ * (S.k*p.1 - S.r) ∈ Icc l u}
  have hU : MeasurableSet U :=
    (show Measurable (fun p : ℝ × ℝ => S.σ * (S.k*p.1 - S.r)) by fun_prop) measurableSet_Icc
  have e (g : Frame → ℝ) : (fun R => U.indicator H ((rect S.D R).1,g R)) =
      (S.band l u).indicator (fun R => H ((rect S.D R).1,g R)) := by
    funext R
    have hx : S.angle R ∈ Icc S.α S.β := by rw [hs.1,hs.2]; exact (rect_range _ _).2
    simp only [U,Set.indicator,Set.mem_ofPred_eq,Strip.band,hx,and_true,Strip.y]
    congr 1
  rw [← integral_indicator (S.band_meas l u),← integral_indicator (S.band_meas l u)]
  have ef : (fun R => U.indicator H (rect S.D R)) =
      (S.band l u).indicator (fun R => H (rect S.D R)) := e S.angle
  rw [← ef,← e (fun R => 1-S.angle R)]
  apply reflect (hm.indicator hU) S
  · rw [ef]
    exact h.indicator (S.band_meas l u)
  rw [e (fun R => 1-S.angle R)]
  exact h'.indicator (S.band_meas l u)

/-- An integral over a full tilted strip is unchanged by replacing the
angular part by the average over the two reflected longitudes. -/
theorem pair_bound (S : Strip) (hs : Cap.complete S) (l u : ℝ)
    {H : ℝ × ℝ → ℝ} {G : Frame → ℝ} (hm : Measurable H)
    (h : Integrable (fun R => H (rect S.D R)) uniform)
    (h' : Integrable (fun R => H ((rect S.D R).1,1-S.angle R)) uniform)
    (hi : Integrable G uniform)
    (hG : ∀ R ∈ S.band l u, H (rect S.D R)+H ((rect S.D R).1,1-S.angle R) ≤ 2*G R) :
    (∫ R in S.band l u, H (rect S.D R) ∂uniform) ≤ ∫ R in S.band l u, G R ∂uniform := by
  have a := setIntegral_mono_on (h.add h').integrableOn (hi.const_mul (2:ℝ)).integrableOn
    (S.band_meas l u) hG
  simp only [Pi.add_apply] at a
  rw [integral_add h.integrableOn h'.integrableOn,← reflect_band S hs l u hm h h',
    integral_const_mul] at a
  linarith only [a]

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
