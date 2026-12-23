import N18.Radial.ThresholdAlign

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Threshold
open N18.Interpolation.LabelLaw.Ball.Offers

variable {p : ℝ} (h : 1/2 ≤ p) (h' : p < 1)

namespace Align
variable {u v : Direction} {L : Frame} (a : Align u v L)
include a

theorem same_start : start v = start u := by simp only [start,a.same]

theorem prepare {P : Direction → Profile} (hp : P v = P u)
    (r t : ℝ) (b : Bool) (x : Frame × Bool) :
    mixedPrep h h' (preparation start) (preparation P) (1/2) r t v b (L*x.1,x.2) =
    mixedPrep h h' (preparation start) (preparation P) (1/2) r t u b x := by
  simp only [mixedPrep,a.weight,a.density h h' b a.same_start,a.density h h' b hp]

theorem inside (x : Table) : demand h h' v (liftFrame L x) = demand h h' u x := by
  simp only [demand,split,preparationAt,liftFrame,a.prepare h h' (P := finish) rfl]

theorem outside (hq : p ≤ 107/200) (x : Table) :
    Bridge.needed h hq v (liftFrame L x) = Bridge.needed h hq u x := by
  simp only [Bridge.needed,split,Bridge.prep,liftFrame,
    a.prepare h (Bridge.strict hq) (P := Bridge.finish) rfl]

end Align

theorem dir_ext {u v : Direction} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) :
    u = v := by
  cases u
  cases v
  congr

theorem neg_weight (p : ℝ) (u : Direction) (b : Bool) :
    prior p (negAxis u) b = prior p u (!b) := by
  cases b <;> norm_num [prior,den,negAxis,sign]

theorem neg_conditional (u : Direction) (b : Bool) :
    conditional h h' (negAxis u) b = conditional h h' u (!b) := by
  unfold conditional
  split <;> apply dir_ext <;> cases b <;> norm_num [steer,den,negAxis,sign]

theorem neg_prepare {P : Direction → Profile} (u : Direction) (hp : P (negAxis u) = P u)
    (r t : ℝ) (b : Bool) (x : Frame × Bool) :
    mixedPrep h h' (preparation start) (preparation P) (1/2) r t (negAxis u) b x =
    mixedPrep h h' (preparation start) (preparation P) (1/2) r t u (!b) x := by
  have he (Q : Direction → Profile) (hq : Q (negAxis u) = Q u) (w : Direction) :
      (preparation Q).density (negAxis u) w x = (preparation Q).density u w x := by
    change fields capAxis (fun t => (Q t).shape) (negAxis u) w x =
      fields capAxis (fun t => (Q t).shape) u w x
    simp only [fields,hq]
  have hs : start (negAxis u) = start u := by simp [start,negAxis]
  simp only [mixedPrep,neg_weight,neg_conditional,he start hs,he P hp]

theorem neg_demand (u : Direction) (x : Table) :
    demand h h' (negAxis u) x = demand h h' u x := by
  simp only [demand,split,preparationAt,neg_prepare h h' (P := finish) u rfl,
    Bool.not_true,Bool.not_false]
  exact add_comm _ _

theorem neg_needed (hq : p ≤ 107/200) (u : Direction) (x : Table) :
    Bridge.needed h hq (negAxis u) x = Bridge.needed h hq u x := by
  simp only [Bridge.needed,split,Bridge.prep,
    neg_prepare h (Bridge.strict hq) (P := Bridge.finish) u rfl,Bool.not_true,Bool.not_false]
  exact add_comm _ _

end Threshold

end
end N18.Interpolation.LabelLaw.Ball
