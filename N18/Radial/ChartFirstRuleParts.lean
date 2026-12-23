import N18.Radial.ChartFirstRuleProcess

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Rules
open Pool


open Fast.Refine.Pooled

variable {n : ℕ} {pay : ByRule.Rule n}
    (L : Layout) (X : Base.Data L) (γ : ℕ) (extra : Bool) (depth : ℕ)
    (hp : Pays pay) (E : Set Table)

include hp

theorem divided_step (B : Book n) (x : L.Cells) :
    let Z := Base.prepare L X γ extra depth
    let D := Pooled.pattern Z
    Step B (ByRule.refined Z D pay B x)
      (if divided D x then allH L X γ E x else 0)
      (if divided D x then allRevenue L X γ E x else 0) := by
  dsimp only [ByRule.refined]
  split
  · exact Rules.process_ok hp (Base.quad_ok L X γ extra depth x)
      (Base.spacing_ok L X γ extra depth x) x.1 extra depth B E
  · exact Step.id B

theorem single_ok (B : Book n) (p : L.Sites) :
    let Z := Base.prepare L X γ extra depth
    let D := Pooled.pattern Z
    let y := portions L D E p
    Step B (ByRule.single Z D pay B p) (fun i => y * L.response p i.1 i.2)
      (y * Fixed.real (best (spot Z p))) := by
  let Z := Base.prepare L X γ extra depth
  let D := Pooled.pattern Z
  have h : bounded (Pooled.total D p) (portions L D E p) := portion_ok L X γ extra depth E p
  change Step B (ByRule.single Z D pay B p)
    (fun i => portions L D E p * L.response p i.1 i.2)
    (portions L D E p * Fixed.real (best (spot Z p)))
  dsimp only [ByRule.single]
  split
  · next e =>
    have y : portions L D E p = 0 :=
      le_antisymm (h.2.2.trans (le_of_eq (by rw [show Pooled.total D p = 0 from e,mass_zero]))) h.2.1
    simp only [y,zero_mul]
    exact Step.id B
  · next e =>
    refine hp B ((spot Z p).weight (Pooled.total D p)) (best (spot Z p))
      (fun i => L.response p i.1 i.2) (portions L D E p) ?_ h.2
    have g := spot_ok L X γ extra depth p
    exact ⟨by
        change (spot Z p).data.first ≠ (spot Z p).data.second
        exact fun t => L.separate p (g.first.symm.trans (t.trans g.second)),
      lt_of_le_of_ne h.1 (Ne.symm e),g.nn,g.features⟩
theorem coarsened (B : Book n) :
    let Z := Base.prepare L X γ extra depth
    let D := Pooled.pattern Z
    Step B (walk (ByRule.single Z D pay) B)
      (∑ x : L.Cells, if divided D x then 0 else allH L X γ E x)
      (∑ x : L.Cells, if divided D x then 0 else allRevenue L X γ E x) := by
  let Z := Base.prepare L X γ extra depth
  let D := Pooled.pattern Z
  have h := walk_all (ByRule.single Z D pay) B
    (fun p i => portions L D E p * L.response p i.1 i.2)
    (fun p => portions L D E p * Fixed.real (best (spot Z p)))
    (Rules.single_ok L X γ extra depth hp E)
  rw [coarse_features L X γ E D] at h
  exact h.mono (coarse_revenue L X γ extra depth E)

end Rules

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
