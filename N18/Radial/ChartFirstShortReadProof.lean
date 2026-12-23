import N18.Radial.ChartFirstShortRead
import N18.Radial.ChartFirstShortProof

namespace N18.Radial.Fast.ShortProduct

theorem eval_eq (x : Word) (p : List Word) : eval x p = evaluate x p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [eval,evaluate,ih,mul_eq]

theorem run_eq (t : Tree) (v : Route) : run t v = t.run true v := by
  induction t generalizing v with
  | leaf _ _ => rw [run,Tree.run,if_pos rfl,eval_eq]
  | node x l r h k => cases v <;> simp only [run,Tree.run,h,k]

theorem query_eq (t : Table) (v : Scan) : query t v = t.query true v := by
  cases v <;> simp only [query,Table.query,negative,Table.negative,run_eq]

theorem pair_eq (v : Duo) (l : Lookup) : pair v l = (readPair v l true).mix := by
  simp only [pair,readPair,query_eq,interpolate,Ends.apply,mul_eq]

theorem value_eq (t : Triple Library) (l : Lookup) (z u : Word) :
    value t l z u = t.value l z u := by
  simp only [value,Triple.value,pair_eq,mul_eq]

theorem measure_eq (v : Duo) (l : Lookup) (a b : Edges.PairIndex) (q : Edges.Request) :
    measure v l a b q = Edges.measure v l a b q := by
  simp only [measure,Edges.measure,interpolate,Ends.apply,mul_eq]

theorem sample_eq (t : Triple Library) (s : Triple Edges.Shelf) (l : Lookup)
    (q : Edges.Request) : sample t s l q = Edges.sample t s l q := by
  simp only [sample,Edges.sample,read,Edges.read,measure_eq,mul_eq]

theorem bounds_eq (B : Triple Partials) (z u : Word) : bounds B z u = B.bounds z u := by
  simp only [bounds,Triple.bounds,hull,Triple.hull,mul_eq]

theorem diagonal_eq (G : Geometry) (B : Triple Partials) (P : Partials) :
    diagonal G B P = Limb.diagonalAt G B P := by
  funext i
  simp only [diagonal,Limb.diagonalAt,rate,Geometry.rate,slope,Geometry.slope,swing,Limb.swing,mul_eq]

theorem bound_eq (G : Geometry) (A : Triple Library) (P : Triple Edges.Shelf)
    (l : Lookup) (p : Edges.Request) :
    bound G A P l p = Limb.bound G A P l p := by
  simp only [bound,Limb.bound,Limb.snapshot,sample_eq,bounds_eq,diagonal_eq]

theorem costs_eq (U : RowFrame) (J : Edges.Store) (y : Word) :
    costs U J y = Limb.value U J y := by
  simp only [costs,Limb.value,Sample.value,value_eq,bound_eq]

theorem prices_eq {r : Fin 13 → ℕ} {c : ℕ} (D : Board r c) (A : Input)
    (b t : Word) (top : Bool) (J : Edges.Store) :
    prices D A b t top J = Limb.prices D A b t top J := by
  simp only [prices,Limb.prices,costs_eq]

end N18.Radial.Fast.ShortProduct
