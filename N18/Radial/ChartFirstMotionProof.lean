import N18.Radial.ChartFirstMotionField
import N18.Radial.ChartFirstMotionTensor

namespace N18.Radial.Fast.ShortProduct.Sparse

open Refine

theorem tensor_full {F : Frame} (h : check F = true) (y p x : Word) (B : Triple Partials)
    (P : Partials) :
    tensor (motion F y p x) B P = save4 (Target.coeff (F.refresh y p x) B P) := by
  have e : at4 (tensor (motion F y p x) B P) = Target.coeff (F.refresh y p x) B P :=
    funext (tensor_eq h y p x B P)
  rw [← e]
  rfl

theorem enclose_eq {F : Frame} (h : check F = true) (y p x : Word) (l : Lookup) (q : Edges.Request)
    (t : Triple Library) (s : Triple Edges.Shelf) :
    enclose F y p x (motion F y p x) l q t s = Target.envelope (refresh F y p x) t s l q := by
  have g (B : Triple Partials) (P : Partials) :
      gradient F y p x B P = (refresh F y p x).grad B P := rfl
  have k (B : Triple Partials) (P : Partials) :
      hessian F y p x B P = (refresh F y p x).hess B P := rfl
  simp only [enclose,Target.envelope,tensor_full h,refresh_eq,g,k]
  rfl

theorem column_eq (F : Frame) (A : Anchor) (r y p : Word) (t : Triple Library) (s : Triple Edges.Shelf) :
    column F (check F) A r y p t s =
      let M := probe F A r y p
      Corners.mk (value t M.atVertex A.z M.u)
        (Target.envelope M.g t s M.nearVertex (Edges.request M.nearVertex.route)) := by
  simp only [column,probe]
  split
  · rename_i h
    rw [enclose_eq h]
  · rfl

theorem totals_eq (U : RowFrame) (J : Edges.Store) (y ny : Word) :
    totals U J (flags U) y ny = Target.totals U J y ny := by
  simp only [totals,entries,flags,Target.totals,samples,save2_ok,column_eq]

theorem vertex_eq (U : RowFrame) (J : Edges.Store) (y : Word) :
    vertex U J (flags U) y y.normal = signedAt noLoss U J y := by
  simp only [vertex,entries,flags,signedAt,RowFrame.samples,save2_ok,column_eq,
    Target.envelope_eq,bound_eq,Limb.bound_eq,probe_eq,value_eq,Sample.value,← Charges.net_eq]

variable {r : Fin 13 → ℕ} {k : ℕ} (D : Board r k) (A : Input) (b t : Word)

theorem fields_eq (top : Bool) (J : Edges.Store) :
    fields D A b t top J = Target.fields D A b t top J := by
  simp only [fields,Target.fields,totals_eq]

theorem field_eq (J : Edges.Store) :
    field D A b t J = signedData noLoss D A b t J := by
  simp only [field,signedData,cache_ok,normal_eq,vertex_eq]

end N18.Radial.Fast.ShortProduct.Sparse
