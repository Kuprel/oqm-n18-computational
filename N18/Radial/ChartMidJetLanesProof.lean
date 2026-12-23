import N18.Radial.ChartMidJetLanes
import N18.Radial.ChartMidJetPointProof

namespace N18.Radial.Fast.ShortProduct.Lanes

theorem ceiling_eq : ceiling = Fused.enclose := by
  funext F y p x d l q t s
  simp only [ceiling,Fused.enclose,sample_eq,bounds_eq,tensor_eq]

theorem lowerBounds_eq : lowerBounds = Ledger.enclose := by
  funext G d l q t s
  simp only [lowerBounds,Ledger.enclose,sample_eq,bounds_eq,tensor_eq]

theorem stage_eq : stage = JetCache.stage := by
  funext top F flag A r y p
  simp only [stage,JetCache.stage,project_eq,nearbyX_eq,motion_eq,ceiling_eq,lowerBounds_eq]

theorem get_eq : get = RouteCache.get := by
  funext a t s
  simp only [get,RouteCache.get,value_eq]

theorem entries_eq : entries = JetCache.entries := by
  funext top U J K y ny
  simp only [entries,JetCache.entries,stage_eq,get_eq]

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem field_eq : field (r:=r) (c:=c) = JetCache.field := by
  funext D A b t J
  simp only [field,JetCache.field,vertex,JetCache.vertex,entries_eq,normal_eq]

theorem fields_eq : fields (r:=r) (c:=c) = JetCache.fields := by
  funext D A b t top J
  simp only [fields,JetCache.fields,totals,JetCache.totals,entries_eq,normal_eq]

theorem line_eq : line (r:=r) (c:=c) = JetCache.line := by
  funext D I J b t
  simp only [line,JetCache.line,field_eq]

end N18.Radial.Fast.ShortProduct.Lanes
