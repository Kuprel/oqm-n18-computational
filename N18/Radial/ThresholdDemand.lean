import N18.Radial.ThresholdCriterion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Threshold
open N18.Interpolation.LabelLaw.Ball.Offers

theorem field_meas (P : Direction → Profile) (u w : Direction) :
    Measurable ((preparation P).density u w) := by
  change Measurable (fields capAxis (fun u => (P u).shape) u w)
  have hx := (cap_obs.proj w).comp (show Measurable (fun x : Frame × Bool => x.1) from measurable_fst)
  have hz := cap_obs.height.comp (show Measurable (fun x : Frame × Bool => x.1) from measurable_fst)
  have hh := (P u).law.smooth
  have hm : MeasurableSet {x : Frame × Bool | x.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  refine Measurable.ite hm ?_ ?_
  · exact measurable_const.mul ((hh.r.measurable.comp hx).sub
      ((measurable_const.mul (hh.u.measurable.comp hx)).add
        ((hz.sub (measurable_const.mul hx)).mul (hh.v.measurable.comp hx))))
  · exact measurable_const.mul ((hh.k.measurable.comp hx).add
      (hz.mul (hh.l.measurable.comp hx)))

theorem split_meas {f : Frame × Bool → ℝ} (hf : Measurable f) : Measurable (split f) :=
  measurable_const.sup (((measurable_of_finite sign).comp measurable_snd).mul (hf.comp measurable_fst))

variable {p : ℝ} (h : 1/2 ≤ p) (h' : p < 1)

theorem mix_meas (P Q : Direction → Profile) (q r t : ℝ) (u : Direction) (a : Bool) :
    Measurable (mixedPrep h h' (preparation P) (preparation Q) q r t u a) :=
  (measurable_const.mul (field_meas P u (conditional h h' u a))).add
    (measurable_const.mul (field_meas Q u (conditional h h' u a)))

theorem demand_meas (u : Direction) : Measurable (demand h h' u) := by
  have hm (a) : Measurable (preparationAt h h' u a) :=
    mix_meas h h' start finish (1/2) (53/100) (interpolation p) u a
  exact (split_meas (hm true)).add (split_meas (hm false))

theorem bridge_meas (hq : p ≤ 107/200) (u : Direction) : Measurable (Bridge.needed h hq u) := by
  have hm (a) : Measurable (Bridge.prep h hq u a) :=
    mix_meas h (Bridge.strict hq) start Bridge.finish (1/2) (107/200) (Bridge.t p) u a
  exact (split_meas (hm true)).add (split_meas (hm false))

end Threshold

end
end N18.Interpolation.LabelLaw.Ball
