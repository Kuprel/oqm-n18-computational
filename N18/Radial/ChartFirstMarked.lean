import N18.Radial.ChartFirstInputs

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Base

variable (L : Layout) (X : Data L) (γ : ℕ) (extra : Bool) (depth : ℕ)

theorem mark {s : Spot} {p : L.Sites}
    (h : s.data.atom 0 = Batch.make L (fun _ => 0) p)
    (hv : s.signed = entry L X p)
    (hf : s.fee = (Fast.Word.encode (Pay.ratio γ) |>.prod s.data.nominal).b) :
    Marked (L.first p) (L.second p) s (fun i => L.response p i.1 i.2)
      (fun b => Fixed.real (read L X p b)) (rad γ * Pay.target L p) := by
  obtain ⟨e₁,e₂,el,eu,_,ef,_⟩ := Batch.Atom.mk.inj h
  refine ⟨e₁,e₂,fun i => L.response_nn p i.1 i.2,?_,?_,?_⟩
  · intro i
    rw [axisWord,e₁,e₂,el,eu]
    exact L.feature_bound p i
  · intro b
    rw [hv]
    exact le_rfl
  · rw [hf,Fast.Word.b_ok,Fast.Word.prod_ok,Fast.Word.encode_ok,ef]
    exact ((Pay.ratio_ok γ).mul (target_ok L p)).2

theorem quad_ok (v : L.Cells) :
    Aligned ((prepare L X γ extra depth).quad v) (plane L (read L X) (rad γ) v) := by
  let p := L.location v false false
  refine ⟨L.first p,L.second p,L.separate p,?_⟩
  intro a b
  obtain ⟨h,j,k⟩ := spot_ok L X γ extra depth v a b
  exact mark L X γ h j k

end Base

namespace Base

variable {n : ℕ} (L : Layout)

theorem walk_ok (next : Book n → L.Cells → Book n) (B : Book n)
    (H : L.Cells → Axis → ℝ) (d : L.Cells → ℝ)
    (h : ∀ C v, Step C (next C v) (H v) (d v)) :
    Step B (walk (r:=L.rows) (c:=L.cols) next B) (∑ v, H v) (∑ v, d v) := by
  have e {A : Type} [AddCommMonoid A] (f : L.Cells → A) : (∑ v, f v) =
      ∑ i : Fin 13, ∑ j : Fin (L.rows i), ∑ k : Fin L.cols,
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

variable (X : Data L) (γ : ℕ) (extra : Bool) (depth : ℕ)

theorem charged (V : Fast.Sheet (n+1)) {F : Field}
    (h : Lower L (read L X) F) (hi : Integrable (realize F) tableLaw)
    (E : Set Table) :
    Step (Book.empty (n+1)) ((prepare L X γ extra depth).collect V)
      (selected L E) (∫ x in E, net L F (rad γ) x ∂tableLaw) := by
  let p := plane L (read L X) (rad γ)
  let Z := prepare L X γ extra depth
  have b := walk_ok L (Z.step V) (Book.empty (n+1))
    (fun v => (p v).moments (L.grid.tile v) v.1 E)
    (fun v => (p v).revenue (L.grid.tile v) v.1 E)
    (fun B v => process_ok (quad_ok L X γ extra depth v) (spacing_ok L X γ extra depth v)
      v.1 extra V depth B E)
  rw [sum_moments] at b
  exact b.mono (h.revenue hi E)

end Base

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
