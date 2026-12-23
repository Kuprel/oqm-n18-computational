import N18.Radial.ChartFirstRouteCache
import N18.Radial.ChartFirstRapidRecover

namespace N18.Radial.Fast.ShortProduct.RouteCache

theorem matrix_eq (d : Matrix) : matrix (square d) = d := by
  funext i j
  simp only [matrix,square,save4_ok]

theorem prepare_eq (U : RowFrame) : prepare U = U := by
  simp only [prepare,buffer,matrix_eq]
  rfl

theorem prepaid_eq (R : Row) : prepaid R = Ledger.prepaid R := by
  simp only [prepaid,Ledger.prepaid,matrix_eq,Ledger.matrix_eq]

theorem stage_eq (top : Bool) (F : Frame) (flag : Bool) (A : Anchor) (r y p : Word) :
    get (stage top F flag A r y p) = Fused.column F flag A r y p := by
  funext t s
  cases top <;> simp only [get,stage,Fused.column,Ledger.shape_eq,Ledger.enclose_eq,
    Bool.false_eq_true,if_false,if_true]

theorem entries_eq (top : Bool) : entries top = Fused.entries := by
  funext U J K y ny
  simp only [entries,Fused.entries,save2_ok,stage_eq]

theorem totals_eq (U : RowFrame) (J : Edges.Store) (K : Two Bool) (y ny : Word) :
    totals U J K (prepaid U.R) y ny = Fused.totals U J K y ny := by
  rw [← Ledger.totals_eq]
  simp only [totals,Ledger.totals,entries_eq,Ledger.entries_eq,prepaid_eq]

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem fields_eq : fields (r:=r) (c:=c) = Fused.fields := by
  funext D A b t top J
  simp only [fields,Fused.fields,prepare_eq,totals_eq]

theorem vertex_eq : vertex = Fused.vertex := by
  funext U J K y ny
  simp only [vertex,Fused.vertex,entries_eq]

theorem field_eq : field (r:=r) (c:=c) = Fused.field := by
  funext D A b t J
  simp only [field,Fused.field,vertex_eq]

theorem line_eq : line (r:=r) (c:=c) = Refine.Panel.line := by
  rw [← Fused.line_eq]
  funext D I J b t
  simp only [line,Fused.line,field_eq]

end N18.Radial.Fast.ShortProduct.RouteCache
