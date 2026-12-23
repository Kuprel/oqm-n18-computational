import N18.Radial.ChartFirstCoarse

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Pool
open Fast.Refine.Pooled


variable {n c : ℕ} {r : Fin 13 → ℕ}

theorem walk_all (next : Book n → Cell r c → Book n) (B : Book n)
    (H : Cell r c → Axis → ℝ) (d : Cell r c → ℝ)
    (h : ∀ C v, Step C (next C v) (H v) (d v)) :
    Step B (walk (r:=r) (c:=c) next B) (∑ v, H v) (∑ v, d v) := by
  have e {A : Type} [AddCommMonoid A] (f : Cell r c → A) : (∑ v, f v) =
      ∑ i : Fin 13, ∑ j : Fin (r i), ∑ k : Fin c,
        ∑ g : Box.Pair, f (g,⟨i,j⟩,k) := by
    rw [Fintype.sum_prod_type,sum_comm,Fintype.sum_prod_type,Fintype.sum_sigma]
  rw [e,e,walk]
  apply Step.fold
  intro C i
  apply Step.fold
  intro U j
  apply Step.fold
  intro V k
  apply Step.quad
  exact fun D g => h _ _


variable (L : Layout) (X : Base.Data L) (γ : ℕ) (extra : Bool) (depth : ℕ)
    (P : Fast.Sheet (n+1)) (E : Set Table)

theorem divided_step (B : Book (n+1)) (x : L.Cells) :
    let Z := Base.prepare L X γ extra depth
    let D := Pooled.pattern Z
    Step B (refined Z D P B x)
      (if divided D x then allH L X γ E x else 0)
      (if divided D x then allRevenue L X γ E x else 0) := by
  dsimp only [refined]
  split
  · rw [dense_process,eager_process,predict_process]
    exact process_ok (Base.quad_ok L X γ extra depth x) (Base.spacing_ok L X γ extra depth x)
      x.1 extra (inflate P) depth B E
  · exact Step.id B

theorem coarsened (B : Book (n+1)) :
    let Z := Base.prepare L X γ extra depth
    let D := Pooled.pattern Z
    Step B (walk (Pooled.single Z D P) B)
      (∑ x : L.Cells, if divided D x then 0 else allH L X γ E x)
      (∑ x : L.Cells, if divided D x then 0 else allRevenue L X γ E x) := by
  let Z := Base.prepare L X γ extra depth
  let D := Pooled.pattern Z
  have h := walk_all (Pooled.single Z D P) B
    (fun p i => portions L D E p * L.response p i.1 i.2)
    (fun p => portions L D E p * Fixed.real (best (spot Z p)))
    (single_ok L X γ extra depth P E)
  rw [coarse_features L X γ E D] at h
  exact h.mono (coarse_revenue L X γ extra depth E)

end Pool

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
