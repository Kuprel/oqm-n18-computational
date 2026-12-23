import N18.Radial.ChartTinyFocusPrice
import N18.Radial.ChartTinyCell

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

/-- The moving meridian is positive throughout the open-left radial
band. Both angular endpoints are included, allowing adjacent panels to
share a boundary. -/
structure Slab where
  L : Leg
  l : ℝ
  u : ℝ
  α : ℝ
  β : ℝ
  ord : α ≤ β

namespace Slab

variable (S : Slab) {T : Tilt} {Q : Scenario} {v p : Axis → ℝ} {x : Table}
  {A d P b : ℝ} {D : Set Table}

def points (T : Tilt) := {x : Table | x ∈ S.L.live T ∧ Interior x.1.1 ∧
  S.L.y T x.1.1 ∈ Ioc S.l S.u ∧ S.L.angle T x.1.1 ∈ Icc S.α S.β}

def cutoff (A d P : ℝ) := if P < d then 0 else min S.u (P/A)

structure Valid (Q : Scenario) (v : Axis → ℝ) (A d : ℝ) : Prop where
  pos : 0 < A
  start : ∀ x ∈ S.points Q.T, d ≤ Q.residual v x
  grow : ∀ x ∈ S.points Q.T, A * S.L.y Q.T x.1.1 ≤ Q.residual v x

theorem valid (h : S.L ∈ Leg.all) (hv : ∀ i, Tiny.partner i → v i = 0)
    (ha : 0 < A) (hr : ∀ x ∈ S.points Q.T, A ≤ Q.T.den S.L.choice * S.L.rate Q x.1.1)
    (hd : ∀ x ∈ S.points Q.T, d ≤ Q.residual v x) :
    S.Valid Q v A d :=
  ⟨ha,hd,fun x hx => S.L.rate_bound h hx.1 hx.2.1 hv (hr x hx)⟩

theorem upper (g : S.Valid Q v A d) (hx : x ∈ S.points Q.T)
    (hc : Q.residual v x ≤ P) : S.L.y Q.T x.1.1 ≤ S.cutoff A d P := by
  rw [cutoff,if_neg (not_lt_of_ge ((g.start x hx).trans hc))]
  refine le_min hx.2.2.1.2 ((le_div_iff₀ g.pos).mpr ?_)
  rw [mul_comm]
  exact (g.grow x hx).trans hc

theorem active (g : S.Valid Q v A d)
    (hp : ∀ x ∈ S.points Q.T, bill mark p x ≤ P)
    (hx : x ∈ sublevel (S.points Q.T) (Q.residual v) p) :
    S.L.y Q.T x.1.1 ∈ Ioc S.l (S.cutoff A d P) :=
  ⟨hx.1.2.2.1.1,S.upper g hx.1 (hx.2.trans (hp x hx.1))⟩

theorem major {F : Table → ℝ} {H : ℝ}
    (sub : D ⊆ S.points T) (cap : ∀ x ∈ D, S.L.y T x.1.1 ≤ b)
    (nn : 0 ≤ H) (ub : ∀ x ∈ D, F x ≤ H) :
    Major D F (H*((S.β-S.α)*max 0 (b-S.l))) := by
  let c := max 0 (b-S.l)
  have hw : 0 ≤ c := le_max_left _ _
  have h : Major D F (H*((S.L.strip T S.α S.β S.ord).weight*((S.l+c)-S.l))) := by
    refine Major.strip S.L.ring.C.straight S.L.ring.b _ (le_add_of_nonneg_right hw) nn ?_
    intro x hx
    have hs := sub hx
    refine ⟨x.1.1,?_,hs.1.1,ub x hx⟩
    rw [Strip.band,S.L.strip_y]
    refine ⟨⟨hs.2.2.1.1.le,(cap x hx).trans ?_⟩,hs.2.2.2⟩
    exact sub_le_iff_le_add'.mp (le_max_right _ _)
  simpa only [Strip.weight,Leg.strip,div_one,add_sub_cancel_left] using h

theorem charges {H : Axis → ℝ} (g : S.Valid Q v A d)
    (hp : ∀ x ∈ S.points Q.T, bill mark p x ≤ P)
    (hn : ∀ i, 0 ≤ H i) (hm : ∀ x ∈ S.points Q.T, ∀ i, mark i x ≤ H i) :
    Charges (sublevel (S.points Q.T) (Q.residual v) p)
      (fun i => H i * ((S.β-S.α)*max 0 (S.cutoff A d P-S.l))) :=
  fun i => S.major (fun _ hx => hx.1) (fun _ hx => (S.active g hp hx).2)
    (hn i) (fun x hx => hm x hx.1 i)

end Slab

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
