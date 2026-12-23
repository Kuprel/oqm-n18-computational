import N18.Radial.ChartFastEdgeProof
import N18.Radial.ChartFastShelf

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart

namespace Edges

theorem reach_eq (t : Tree) (p : Route) :
    reach t ((prepare 11 t).map Compiled.ix) p (mark 11 p) = t.run false p := by
  cases e : prepare 11 t with
  | none => rfl
  | some Q => exact (prepare_ok e).correct p

theorem fetch_eq (t : Table) (s : Scan) : fetch t (indexes t) (request s) = t.query false s := by
  cases s <;> simp only [indexes,request,fetch,reach_eq,Table.query,Table.negative]

theorem measure_eq (v : Duo) (u : Lookup) :
    measure v u (indexes v.base) (indexes v.dest) (request u.route) = readPair v u false := by
  rw [measure,fetch_eq,fetch_eq,readPair]

theorem read_eq (t : Library) (l : Lookup) :
    read t (shelf t) l (request l.route) = t.read l := by
  simp only [read,shelf,measure_eq,fetch_eq,Library.read,Lookup.adjust]

theorem bound_eq (G : Geometry) (A : Triple Library) (l : Lookup) :
    bound G A (shelves A) l (request l.route) = G.bound A l := by
  simp only [bound,sample,shelves,read_eq,Geometry.bound,Triple.sample]

theorem value_eq (U : RowFrame) (y : Word) :
    value U (load U.R.sw.source) y = U.actual y := by
  simp only [value,load,save2_ok,bound_eq,RowFrame.actual,Sample.bound]

theorem price_eq {r : Fin 13 → ℕ} {c : ℕ} (D : Board r c) (A : Input) (b t : Word) (top : Bool)
    (e : ∀ i, (A.sweeps.get i).source = (A.sweeps.get 0).source) :
    prices D A b t top (load (A.sweeps.get 0).source) = costs D A b t top := by
  rw [← rowCosts_eq,prices,rowCosts]
  apply congrArg keep
  funext i
  rw [← e i]
  apply congrArg cache
  funext j
  apply congrArg cache
  funext k
  exact value_eq _ _

end Edges
end N18.Radial.Fast
