import N18.Radial.ChartFirstJetCache
import N18.Radial.ChartFirstRoutePricing

namespace N18.Radial.Fast.ShortProduct.JetCache

theorem direction_eq {F : Frame} (h : Sparse.check F = true) (y p x : Word) :
    direction (Fused.motion F y p x) = (refresh F y p x).dx := by
  funext ⟨a,j⟩
  rw [Fused.motion_eq,refresh_eq]
  cases a
  · exact congrArg Sparse.Shift.dx (Sparse.polar_eq F y p x j).symm
  · exact congrArg Refine.Locked.Axis.dx (Sparse.planar_eq h y p x j).symm

theorem shape_eq {F : Frame} (h : Sparse.check F = true) (y p x : Word) :
    shape F y p x (Fused.motion F y p x) = Ledger.shape F y p x := by
  rw [shape,direction_eq h]
  rfl

theorem stage_eq (top : Bool) (F : Frame) (A : Anchor) (r y p : Word) :
    stage top F (Sparse.check F) A r y p = RouteCache.stage top F (Sparse.check F) A r y p := by
  by_cases h : Sparse.check F = true
  · cases top <;> simp only [stage,RouteCache.stage,h,if_true,Bool.false_eq_true,if_false,shape_eq h]
  · simp only [stage,RouteCache.stage,h,Bool.false_eq_true,if_false]

theorem entries_eq (top : Bool) (U : RowFrame) (J : Edges.Store) (y ny : Word) :
    entries top U J (Sparse.flags U) y ny = RouteCache.entries top U J (Sparse.flags U) y ny := by
  simp only [entries,RouteCache.entries,Sparse.flags,save2_ok,stage_eq]

theorem totals_eq (U : RowFrame) (J : Edges.Store) (C : Four (ℤ × Enclosure)) (y ny : Word) :
    totals U J (Sparse.flags U) C y ny = RouteCache.totals U J (Sparse.flags U) C y ny := by
  simp only [totals,RouteCache.totals,entries_eq]

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem fields_eq : fields (r:=r) (c:=c) = RouteCache.fields := by
  funext D A b t top J
  simp only [fields,RouteCache.fields,totals_eq]

theorem vertex_eq (U : RowFrame) (J : Edges.Store) (y ny : Word) :
    vertex U J (Sparse.flags U) y ny = RouteCache.vertex U J (Sparse.flags U) y ny := by
  simp only [vertex,RouteCache.vertex,entries_eq]

theorem field_eq : field (r:=r) (c:=c) = RouteCache.field := by
  funext D A b t J
  simp only [field,RouteCache.field,vertex_eq]

theorem line_eq : line (r:=r) (c:=c) = Refine.Panel.line := by
  rw [← RouteCache.line_eq]
  funext D I J b t
  simp only [line,RouteCache.line,field_eq]

end N18.Radial.Fast.ShortProduct.JetCache
