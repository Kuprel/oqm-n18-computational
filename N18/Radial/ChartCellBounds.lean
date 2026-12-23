import N18.Radial.ChartSlackJet

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


open Bank Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers


namespace Patchwork

variable (L : Layout) (u : Series.Cell) (v : L.Cells) {q : Ball.Data} {d : ℝ} {ps : List Patch}
    {P : Profile} (hq : Matches q P) (hd : d ≠ 0) (hb : u.bias.1 ≤ 70000 ∧ u.bias.2 ≤ 70000)

include hq hd hb

theorem demand_branch :
    Branch (function L.grid (u.panel P d).surface v) (Jet.selected (F L u v q d)) := by
  have h := (zone L.grid u v).good hb
  exact (Jet.choose ((zone L.grid u v).signed_ok q d v.1.1 v.1.2 h)).replace
    (fun _ hx => surface_eq L.grid u v hq hd hx)

theorem slack_branch (hp : ps.all matchPair = true) :
    Branch (-(function L.grid ((u.panel P d).excess ps) v))
      (Jet.residual (F L u v q d) (I L u v d ps)) := by
  have h := (zone L.grid u v).good hb
  have hi : (I L u v d ps).Smooth := Zone.incidence_ok _ _ _ _ _ _
  exact (Jet.complement ((zone L.grid u v).signed_ok q d v.1.1 v.1.2 h) hi).replace
    (fun _ hx => congrArg Neg.neg (slack L u v q d ps hq hd hp hx))

variable {U : Four → Hessian} {r m : Four → ℝ} {δ : ℝ}

theorem upper (hn : valid U) (he : ∀ G, Jet.selected (F L u v q d) G → vertical U G)
    (hm : ∀ k, Jet.demand (F L u v q d) (vertex k) + small (U k) ≤ m k) :
    Upper (function L.grid (u.panel P d).surface v) m := by
  apply ((demand_branch L u v hq hd hb).mono he).upper hn
  intro k
  rw [surface_eq L.grid u v hq hd (vertex_mem k)]
  exact hm k

theorem lower (hp : ps.all matchPair = true) (hn : valid U)
    (he : ∀ G, Jet.residual (F L u v q d) (I L u v d ps) G → bounded U r G)
    (hδ : ∀ x ∈ cube Pair, δ ≤ (I L u v d ps).val x - Jet.demand (F L u v q d) x)
    (hm : ∀ k, guarded ((I L u v d ps).val (vertex k) - Jet.demand (F L u v q d) (vertex k))
      (r k) (m k) δ (U k)) : Lower (function L.grid ((u.panel P d).excess ps) v) m := by
  apply ((slack_branch L u v hq hd hb hp).mono he).lower hn (δ := δ)
  · intro x hx
    rw [slack L u v q d ps hq hd hp hx]
    exact hδ x hx
  · intro k
    rw [slack L u v q d ps hq hd hp (vertex_mem k)]
    exact hm k

end Patchwork
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
