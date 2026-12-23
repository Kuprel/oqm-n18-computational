import N18.Radial.ChartMidJetFrameField
import N18.Radial.ChartMidJetJointProof

namespace N18.Radial.Fast.ShortProduct.ByRow

open Joint (Material load)

theorem motion_eq (F : Frame) (L : Line) (y p x : Word) :
    motion (ready F L) F y p x = Fused.motion F y p x := by
  simp only [motion,Fused.motion,ready,run,save2_ok,polar]

theorem stage_eq (F : Frame) (L : Line) (top flag : Bool) (v r y p : Word) :
    stage (ready F L) (Bolt.mul r r).half top F flag (L.anchor v) r y p =
      Joint.stage top F flag (L.anchor v) r y p := by
  simp only [stage,Joint.stage,motion_eq]
  rfl

theorem entries_eq (top : Bool) (U : RowFrame) (J : Two Material) (K : Two Bool) (y ny : Word) :
    entries (table U) top U J K y ny = Joint.entries top U J K y ny := by
  simp only [entries,Joint.entries,table,save2_ok,stage_eq]

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem field_joint : field (r:=r) (c:=c) = Joint.field := by
  funext D A b t J
  simp only [field,Joint.field,vertex,Joint.vertex,entries_eq]

theorem fields_joint : fields (r:=r) (c:=c) = Joint.fields := by
  funext D A b t top J
  simp only [fields,Joint.fields,totals,Joint.totals,entries_eq]

variable (D : Board r c) (A : Input) (b t : Word)
    (J : Edges.Store) (h : ∀ i, (A.sweeps.get i).source = (A.sweeps.get 0).source)

include h

theorem field_eq : field D A b t (load (A.sweeps.get 0).source J) = JetCache.field D A b t J := by
  rw [field_joint,Joint.field_eq _ _ _ _ _ h]

theorem fields_eq (top : Bool) :
    fields D A b t top (load (A.sweeps.get 0).source J) = JetCache.fields D A b t top J := by
  rw [fields_joint,Joint.fields_eq _ _ _ _ _ h]

end N18.Radial.Fast.ShortProduct.ByRow
