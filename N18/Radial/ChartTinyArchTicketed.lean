import N18.Radial.ChartTinyArchLayer

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


variable {g : Base} {T : Tilt} {B : Panel} {l u : ℚ}

theorem panel_good (h : Setup g T) (hb : B.good)
    (hl : l < u) {a b : ℚ} (ha : 0 ≤ a) (h₁ : a ≤ b) {d : Table → ℝ}
    (hd : ∀ x ∈ (panel T B l u).cut 1, line a b ((panel T B l u).param x) ≤ d x) :
    (panel T B l u).Good d ⟨meters g B l u,a,b,1⟩ := by
  refine ⟨ha,h₁,by simp,meter_nn g B l u,hd,?_,?_⟩
  · intro p x hx
    have hz := (billed_ok h hb hx).1.upper hx.1.2 p
    exact le_trans (le_of_eq (congrArg (bill mark (vector p)) (B.sector.tag_eq _ hx.1.1))) hz
  intro i f hf F P Q hQ hF
  exact layer h hb hl i hf hQ hF

theorem Region.Good.solo {S : Region} {d : Table → ℝ} {b : Block} (h : S.Good d b) :
    Cover d (S.cut b.frac) [b] :=
  Cover.cons h (Cover.nil (Subset.refl ∅)) (subset_union_left)

theorem freesize (h : Setup g T) (hb : B.good) (hl : l < u) (i : Axis) :
    Major ((panel T B l u).cut 1) (Cap.mid i) ((meters g B l u).cap i:ℝ) := by
  refine (layer h hb hl i (by simp : (1:ℝ) ∈ Ioc 0 1) (F := Cap.mid i)
    (P := 1) (Q := 0) le_rfl (by simp)).widen (le_of_eq ?_)
  norm_num [gain]

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
