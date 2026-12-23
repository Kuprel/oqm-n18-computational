import N18.Radial.ChartFirstBoltField
import N18.Radial.ChartFirstBoltProof
import N18.Radial.ChartFirstAnisoCache

namespace N18.Radial.Fast.ShortProduct.Bolt

theorem eval_eq (x : Word) (p : List Word) : eval x p = ShortProduct.eval x p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp only [eval,ShortProduct.eval,ih,mul_eq,Word.sumB_eq]

theorem run_eq (t : Tree) (p : Route) : run t p = ShortProduct.run t p := by
  induction t generalizing p with
  | leaf => simp only [run,ShortProduct.run,eval_eq]
  | node v a b i j =>
    cases p <;> simp only [run,ShortProduct.run,i,j]

theorem negative_eq : negative = ShortProduct.negative := by
  funext t r
  simp only [negative,ShortProduct.negative,run_eq,Word.oppB_eq]

theorem query_eq : query = ShortProduct.query := by
  funext t s
  cases s <;> simp only [query,ShortProduct.query,negative_eq,run_eq]

theorem pair_eq : pair = ShortProduct.pair := by
  funext v l
  simp only [pair,ShortProduct.pair,query_eq,interpolate,ShortProduct.interpolate,mul_eq,
    Word.sumB_eq]

theorem value_eq : value = ShortProduct.value := by
  funext t l z u
  simp only [value,ShortProduct.value,pair_eq,Word.sumB_eq,mul_eq]

theorem measure_eq : measure = ShortProduct.measure := by
  funext v l a b q
  simp only [measure,ShortProduct.measure,interpolate,ShortProduct.interpolate,mul_eq,Word.sumB_eq]

theorem read_eq : read = ShortProduct.read := by
  funext t s l q
  simp only [read,ShortProduct.read,measure_eq,mul_eq,Word.sumB_eq]

theorem sample_eq : sample = ShortProduct.sample := by
  funext t s l q
  simp only [sample,ShortProduct.sample,read_eq]

theorem bounds_eq : bounds = ShortProduct.bounds := by
  funext P z u
  simp only [bounds,ShortProduct.bounds,hull,ShortProduct.hull,mul_eq,Word.sumB_eq]

theorem normal_eq : normal = ShortProduct.normal := by
  funext a
  simp only [normal,ShortProduct.normal,Word.subB_eq,mul_eq]

theorem project_eq : project = ShortProduct.project := by
  funext A d
  simp only [project,ShortProduct.project,Word.sumB_eq,mul_eq]

theorem nearbyX_eq : nearbyX = ShortProduct.nearbyX := by
  funext x r
  simp only [nearbyX,ShortProduct.nearbyX,mul_eq,Word.sumB_eq,normal_eq]

theorem motion_eq : motion = Sparse.motion := by
  funext F y p x
  simp only [motion,Sparse.motion,normal_eq,Word.sumB_eq,Word.subB_eq,Word.oppB_eq,mul_eq]

theorem tensor_eq : tensor = Sparse.tensor := by
  funext d B P
  simp only [tensor,Sparse.tensor,bend2,Static.bend,bend,Sparse.bend,mul_eq,Word.sumB_eq]

theorem enclose_eq : enclose = Sparse.enclose := by
  funext F y p x d l q t s
  simp only [enclose,Sparse.enclose,sample_eq,bounds_eq,tensor_eq]

theorem column_eq : column = Sparse.column := by
  funext F flag A r y p
  simp only [column,Sparse.column,project_eq,nearbyX_eq,motion_eq,enclose_eq,value_eq]

theorem entries_eq : entries = Sparse.entries := by
  funext U J K y ny
  simp only [entries,Sparse.entries,column_eq]

theorem vertex_eq : vertex = Sparse.vertex := by
  funext U J K y ny
  simp only [vertex,Sparse.vertex,entries_eq]

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem field_eq : field (r:=r) (c:=c) = Sparse.field := by
  funext D A b t J
  simp only [field,Sparse.field,vertex_eq,normal_eq]

theorem line_eq : line (r:=r) (c:=c) = Refine.Panel.line := by
  funext D I J b t
  simp only [line,Refine.Panel.line,field_eq]

end N18.Radial.Fast.ShortProduct.Bolt
