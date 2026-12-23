import N18.Radial.ChartFirstChosen

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Pool
open Fast.Refine.Pooled


variable (L : Layout) (X : Base.Data L) (γ : ℕ) (extra : Bool) (depth : ℕ)

theorem spot_fee {r : Fin 13 → ℕ} {c : ℕ} (Z : Test r c) (p : Vertex r c) :
    (spot Z p).fee = (Z.gamma.prod (spot Z p).data.nominal).b := by
  simp only [spot]

theorem spot_ok (p : L.Sites) :
    Marked (L.first p) (L.second p) (spot (Base.prepare L X γ extra depth) p)
      (fun i => L.response p i.1 i.2)
      (fun b => Fixed.real (Base.read L X p b)) (rad γ * Pay.target L p) := by
  refine Base.mark L X γ ?_ ?_ ?_
  · rcases p with ⟨g,⟨i,j⟩,k⟩
    have e := congrArg (fun z : Fast.Site => z.w.atom 0) (Fast.board_site L i j k g)
    exact e.trans (Fast.weights_atom L i j k g (fun _ => 0))
  · rfl
  · simpa only [Base.prepare] using spot_fee (Base.prepare L X γ extra depth) p

theorem portion_ok (E : Set Table) (p : L.Sites) :
    let D := Pooled.pattern (Base.prepare L X γ extra depth)
    bounded (Pooled.total D p) (portions L D E p) := by
  refine portions_bound L (Pooled.pattern (Base.prepare L X γ extra depth)) E ?_ p
  intro x u v
  rw [part_ok,localVolume]
  split
  · exact bounded_zero
  · exact ⟨le_trans (zero_le_one : (0:ℤ) ≤ 1) (le_max_left _ _),
      (volume_range _ _ _ _ _).1,(volume_range _ _ _ _ _).2.trans
        ((Base.spacing_ok L X γ extra depth x).weight u v)⟩

variable {n : ℕ}

theorem single_ok (P : Fast.Sheet (n+1)) (E : Set Table) (B : Book (n+1)) (p : L.Sites) :
    let Z := Base.prepare L X γ extra depth
    let D := Pooled.pattern Z
    let y := portions L D E p
    Step B (Pooled.single Z D P B p) (fun i => y * L.response p i.1 i.2)
      (y * Fixed.real (best (spot Z p))) := by
  let Z := Base.prepare L X γ extra depth
  let D := Pooled.pattern Z
  have h : bounded (Pooled.total D p) (portions L D E p) := portion_ok L X γ extra depth E p
  change Step B (Pooled.single Z D P B p)
    (fun i => portions L D E p * L.response p i.1 i.2)
    (portions L D E p * Fixed.real (best (spot Z p)))
  dsimp only [Pooled.single]
  split
  · next e =>
    have y : portions L D E p = 0 :=
      le_antisymm (h.2.2.trans (le_of_eq (by rw [show Pooled.total D p = 0 from e,mass_zero]))) h.2.1
    simp only [y,zero_mul]
    exact Step.id B
  · next e =>
    rw [dense_assign,predict_assign]
    refine Step.corner (w:=(spot Z p).weight (Pooled.total D p)) (y:=portions L D E p)
      B (inflate P) (best (spot Z p)) ?_ h.2
    have g := spot_ok L X γ extra depth p
    exact ⟨by
        change (spot Z p).data.first ≠ (spot Z p).data.second
        exact fun t => L.separate p (g.first.symm.trans (t.trans g.second)),
      lt_of_le_of_ne h.1 (Ne.symm e),g.nn,g.features⟩

end Pool

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
