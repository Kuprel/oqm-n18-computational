import N18.Radial.ChartMidJetBlendField
import N18.Radial.ChartMidJetBlendProof

namespace N18.Radial.Fast.ShortProduct.Blend

theorem ceiling_eq : ceiling = Fused.enclose := by
  funext F y p x d l q t s
  simp only [ceiling,Fused.enclose,sample_eq]

theorem floor_eq : floor = Ledger.enclose := by
  funext G d l q t s
  simp only [floor,Ledger.enclose,sample_eq]

theorem stage_eq : stage = JetCache.stage := by
  funext top F flag A r y p
  simp only [stage,JetCache.stage,ceiling_eq,floor_eq]

theorem get_eq : get = RouteCache.get := by
  funext a t s
  simp only [get,RouteCache.get,value_eq]

theorem entries_eq : entries = JetCache.entries := by
  funext top U J K y ny
  simp only [entries,JetCache.entries,stage_eq,get_eq]

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem field_eq : field (r:=r) (c:=c) = JetCache.field := by
  funext D A b t J
  simp only [field,JetCache.field,vertex,JetCache.vertex,entries_eq]

theorem fields_eq : fields (r:=r) (c:=c) = JetCache.fields := by
  funext D A b t top J
  simp only [fields,JetCache.fields,totals,JetCache.totals,entries_eq]

theorem line_eq : line (r:=r) (c:=c) = JetCache.line := by
  funext D I J b t
  simp only [line,JetCache.line,field_eq]

end N18.Radial.Fast.ShortProduct.Blend
