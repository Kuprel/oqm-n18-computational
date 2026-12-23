import N18.Radial.ChartMidJetJoint
import N18.Radial.ChartMidJetCompactProof
import N18.Radial.ChartMidJetBanksRoute

namespace N18.Radial.Fast.ShortProduct.Joint

theorem stage_eq (top : Bool) (F : Frame) (flag : Bool) (A : Anchor) (r y p : Word)
    (t : Triple Library) (s : Triple Edges.Shelf) :
    stage top F flag A r y p (prepare t s) =
      RouteCache.get (JetCache.stage top F flag A r y p) t s := by
  cases flag <;> cases top <;>
    simp only [stage,prepare,JetCache.stage,RouteCache.get,Banks.ceiling,Banks.floor,Fused.enclose,Ledger.enclose,
      if_true,Bool.false_eq_true,if_false,Banks.sample_eq] <;> rw [Compact.value_eq] <;> rfl

theorem entries_eq (top : Bool) (U : RowFrame) (J : Edges.Store) (K : Two Bool) (y ny : Word) :
    entries top U (load U.R.sw.source J) K y ny = JetCache.entries top U J K y ny := by
  simp only [entries,JetCache.entries,load,save2_ok,stage_eq]

theorem vertex_eq (U : RowFrame) (J : Edges.Store) (K : Two Bool) (y ny : Word) :
    vertex U (load U.R.sw.source J) K y ny = JetCache.vertex U J K y ny := by
  simp only [vertex,JetCache.vertex,entries_eq]

theorem totals_eq (U : RowFrame) (J : Edges.Store) (K : Two Bool) (C : Four (ℤ × Enclosure))
    (y ny : Word) :
    totals U (load U.R.sw.source J) K C y ny = JetCache.totals U J K C y ny := by
  simp only [totals,JetCache.totals,entries_eq]

variable {r : Fin 13 → ℕ} {c : ℕ} (D : Board r c) (A : Input) (b t : Word)
    (J : Edges.Store) (h : ∀ i, (A.sweeps.get i).source = (A.sweeps.get 0).source)

include h

theorem field_eq : field D A b t (load (A.sweeps.get 0).source J) = JetCache.field D A b t J := by
  simp only [field,JetCache.field]
  apply congrArg keep
  funext i
  apply congrArg cache
  funext j
  apply congrArg cache
  funext k
  rw [← h i]
  exact vertex_eq _ _ _ _ _

theorem fields_eq (top : Bool) :
    fields D A b t top (load (A.sweeps.get 0).source J) = JetCache.fields D A b t top J := by
  simp only [fields,JetCache.fields]
  apply congrArg keep
  funext i
  apply congrArg cache
  funext j
  apply congrArg cache
  funext k
  rw [← h i]
  exact totals_eq _ _ _ _ _ _

end N18.Radial.Fast.ShortProduct.Joint
