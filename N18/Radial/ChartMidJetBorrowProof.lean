import N18.Radial.ChartMidJetRapid
import N18.Radial.ChartFirstJetCacheProof

namespace N18.Radial.Fast.ShortProduct.Borrow

theorem descend_eq (x : Word) (p : List Word) : descend x p = Fused.descend x p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [descend,Fused.descend,ih]

theorem eval_eq (x : Word) (p : List Word) : eval x p = Fused.eval x p := by
  simp only [eval,Fused.eval,descend_eq]

theorem run_eq (t : Tree) (d : Route) : run t d = Fused.run t d := by
  induction t generalizing d with
  | leaf => simp only [run,Fused.run,eval_eq]
  | node _ _ _ il ir => cases d <;> simp only [run,Fused.run,il,ir]

theorem query_eq (t : Table) (d : Scan) : query t d = Fused.query t d := by
  cases d <;> simp only [query,Fused.query,negative,Fused.negative,run_eq]

theorem value_eq : value = Fused.value := by
  funext t l z u
  simp only [value,Fused.value,pair,Fused.pair,query_eq]

theorem visit_eq (t : Tree) (k : Edges.Index) (m : Edges.Mark) :
    visit t k m = Edges.run t k m := by
  induction t generalizing k m with
  | leaf => cases m <;> rfl
  | node _ _ _ il ir =>
    cases k <;> cases m <;> simp only [visit,Edges.run,il,ir]

theorem fetch_eq (t : Table) (i : Edges.PairIndex) (q : Edges.Request) :
    fetch t i q = Edges.fetch t i q := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> cases q <;> simp only [fetch,Edges.fetch,reach,Edges.reach,visit_eq]

theorem sample_eq : sample = Fused.sample := by
  funext t i l q
  simp only [sample,Fused.sample,read,Fused.read,measure,Fused.measure,fetch_eq]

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

end N18.Radial.Fast.ShortProduct.Borrow
