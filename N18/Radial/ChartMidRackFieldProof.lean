import N18.Radial.ChartMidRackField
import N18.Radial.ChartMidRackTableProof

namespace N18.Radial.Fast.ShortProduct.Rack

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem base_index (a : Couplet.Catalog) : (index a).base = a := rfl

theorem stage_eq (P : ByRow.Values) (spread : Word) (F : Frame)
    (flag : Bool) (A : Anchor) (r y p : Word) (J : Two Couplet.Catalog) :
    stage P spread F flag A r y p (prepare J) = Shop.stage P spread F flag A r y p J := by
  cases flag <;> simp only [stage,Shop.stage,Bool.false_eq_true,↓reduceIte,prepare,second_eq,base_index]

theorem vertex_eq (W : ByRow.Table) (U : RowFrame) (J : Two Couplet.Catalog)
    (K : Two Bool) (y ny : Word) :
    vertex W U (prepare J) K y ny = Shop.vertex W U J K y ny := by
  simp only [vertex,Shop.vertex,stage_eq]

theorem fields_eq {r : Fin 13 → ℕ} {c : ℕ} (D : Board r c) (A : Input) (b t : Word)
    (J : Two Couplet.Catalog) :
    fields D A b t (prepare J) = Shop.fields D A b t J := by
  simp only [fields,Shop.fields,vertex_eq]

theorem fields_correct {r : Fin 13 → ℕ} {c : ℕ} (D : Board r c) (A : Input) (b t : Word)
    (J : Two Joint.Material) :
    fields D A b t (prepare (Couplet.prepare J)) = Joint.fields D A b t true J := by
  rw [fields_eq,Shop.fields_correct]

end N18.Radial.Fast.ShortProduct.Rack
