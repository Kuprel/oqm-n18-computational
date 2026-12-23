import N18.Radial.ChartFirstFixedDiagonal
import N18.Radial.ChartFirstDualPage

namespace N18.Radial.Fast.Refine.FixedTilt


theorem same (A : Anchor) (W : Sizes) (g : Pair) (a : Bool) (v : Word)
    (G : Geometry) (M : Triple Library) (S : Triple Edges.Shelf) (l : Lookup)
    (p : Edges.Request) :
    noLoss A W g a ⟨v,bound G M S l p⟩ = noLoss A W g a ⟨v,Edges.bound G M S l p⟩ := by
  rcases g with ⟨b,_|_⟩ <;>
    simp only [noLoss,Enclosure.signed,Enclosure.fine,Enclosure.upper,sum4,
      if_true,Bool.false_eq_true,if_false,bound_diag]

theorem atVertex_eq (U : RowFrame) (J : Edges.Store) (y : Word) :
    atVertex U J y = signedAt noLoss U J y := by
  simp only [atVertex,signedAt,save2_ok,same]

variable {r : Fin 13 → ℕ} {k n : ℕ}

theorem field_eq (D : Board r k) (I : Input) (c t : Word) (J : Edges.Store) :
    field D I c t J = signedData noLoss D I c t J := by
  simp only [field,signedData,atVertex_eq]

open N18.Interpolation.LabelLaw.Ball.Chart.First

theorem assign_eq (P : Quick.Guide (n+1)) : assign P = Quick.assign P := by
  funext B w m
  simp only [assign,Quick.assign,Limb.update_eq,dense_push,Book.push]

theorem cost_eq (V : Sheet n) : cost V = Dense.cost V := by
  funext a
  simp only [cost,Limb.numerator_eq,dense_cost,predict_cost,Book.cost]

variable (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (I : Input) (J : Edges.Store) (M : Market) (W : Sheet 1) (c t : Word)
    (P : Sheet (n+1)) (extra : Bool) (depth q : ℕ) (gamma : Word) (f : ℤ → Bool)

theorem plain_eq :
    atPoint false D U dy I J M W c t P extra depth q gamma f =
      Quick.atPoint D U dy I J M c t P extra depth q gamma f := by
  simp only [atPoint,score,field_eq,assign_eq,cost_eq,Bool.false_eq_true,if_false,
    Quick.atPoint,Quick.score,ByRule.score]

theorem cap_eq :
    atPoint true D U dy I J M W c t P extra depth q gamma f =
      Cap.atPoint D U dy I J M W c t P extra depth q gamma f := by
  simp only [atPoint,score,field_eq,assign_eq,cost_eq,if_true,Cap.atPoint,Cap.score]

end N18.Radial.Fast.Refine.FixedTilt
