import N18.Radial.ChartMidJetTail
import N18.Radial.ChartMidJetLanesProof
import N18.Radial.ChartMidJetIndexProof

namespace N18.Radial.Fast.ShortProduct.Horner

open DirectPath

theorem roll_eq (x : Word) (p : List Word) (lo hi : Int64) :
    roll x p lo hi = p.foldl (item x) ⟨lo,hi,none⟩ := by
  induction p generalizing lo hi with
  | nil => rfl
  | cons a p ih =>
    rw [roll,List.foldl_cons]
    simp only [item,Fused.addPair]
    split_ifs <;> first | rfl | exact ih _ _

theorem fold_eq (x : Word) (p : List Word) :
    p.reverse.foldl (item x) Word.zero = Lanes.descend x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    rfl

theorem eval_eq (x : Word) (p : List Word) : eval x p.reverse = Borrow.eval x p := by
  rw [Borrow.eval_eq,← Lanes.eval_eq]
  simp only [eval,Lanes.eval,roll_eq,List.reverse_reverse]
  split
  · exact fold_eq x p
  · rfl

theorem atom_eq (t : Tree) (r : Route) :
    atom (cells t) t r (locate 11 r) = Borrow.run t r := by
  cases h : locate 11 r with
  | none => rfl
  | some e =>
    by_cases g : e.key < 2048
    · simp only [atom,leafAt,cells,dif_pos g,cache_ok]
      cases v : leaf 11 e.key t with
      | none => rfl
      | some p => exact (eval_eq _ p).trans (atom_ok _ _ _ _ _ h v)
    · simp only [atom,leafAt,dif_neg g]

theorem query_eq (t : Table) (r : Scan) :
    query t (points t) r (DirectPath.index r) = Borrow.query t r := by
  cases r <;> simp only [query,DirectPath.index,points,atom_eq,Borrow.query,Borrow.negative]

theorem value_eq (t : Triple Library) (s : Triple Edges.Shelf) (l : Lookup) (z u : Word) :
    value (prepare t s) l (DirectPath.index l.route) z u = Fused.value t l z u := by
  rw [← Borrow.value_eq]
  simp only [value,prepare,pairMap,pair,query_eq,Borrow.value,Borrow.pair,
    Lanes.acc_eq,Lanes.interpolate_eq]

end N18.Radial.Fast.ShortProduct.Horner
