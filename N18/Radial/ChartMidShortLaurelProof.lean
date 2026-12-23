import N18.Radial.ChartMidShortLaurel
import N18.Radial.ChartMidShortShelfProof

namespace N18.Radial.Fast.ShortProduct.ShortLaurel

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem stage_eq (P : ByRow.Values) (spread : Word) (F : Frame)
    (flag : Bool) (A : Anchor) (r y p : Word) (J : Two Couplet.Catalog) :
    stage P spread F flag A r y p (Rack.prepare J) = Laurel.stage P spread F flag A r y p J := by
  cases flag <;> simp only [stage,Laurel.stage,Bool.false_eq_true,↓reduceIte,
    Rack.prepare,Rack.second_eq,Rack.base_index,ShortShelf.first_eq]

theorem vertex_eq (W : ByRow.Table) (U : RowFrame) (J : Two Couplet.Catalog)
    (K : Two Bool) (y ny : Word) :
    vertex W U (Rack.prepare J) K y ny = Laurel.vertex W U J K y ny := by
  simp only [vertex,Laurel.vertex,stage_eq]

theorem field_eq {r : Fin 13 → ℕ} {c : ℕ} (D : Board r c) (A : Input) (b t : Word)
    (J : Two Couplet.Catalog) :
    field D A b t (Rack.prepare J) = Laurel.field D A b t J := by
  simp only [field,Laurel.field,vertex_eq]

end N18.Radial.Fast.ShortProduct.ShortLaurel
