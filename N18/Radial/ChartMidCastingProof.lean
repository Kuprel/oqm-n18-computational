import N18.Radial.ChartMidCasting
import N18.Radial.ChartMidDuplexProof
import N18.Radial.ChartMidJetFrameProof

namespace N18.Radial.Fast.ShortProduct.Couplet

theorem material (a : Joint.Material) : (openBook a).material = a := rfl

theorem stage_eq (F : Frame) (L : Line) (flag : Bool) (v r y p : Word) (a : Joint.Material) :
    stage (ByRow.ready F L) (Bolt.mul r r).half F flag (L.anchor v) r y p (openBook a) =
      Shortcuts.stage F flag (L.anchor v) r y p a := by
  cases flag
  · rfl
  · simp only [stage,Shortcuts.stage,if_true,material,ByRow.motion_eq,first_eq]
    rfl

theorem vertex_eq (U : RowFrame) (J : Two Joint.Material) (K : Two Bool) (y ny : Word) :
    vertex (ByRow.table U) U (prepare J) K y ny = Shortcuts.vertex U J K y ny := by
  simp only [vertex,Shortcuts.vertex,ByRow.table,prepare,Fast.save2_ok,stage_eq]

theorem field_eq {r : Fin 13 → ℕ} {c : ℕ} (D : Board r c) (A : Input) (b t : Word)
    (J : Two Joint.Material) :
    field D A b t (prepare J) = Joint.field D A b t J := by
  rw [← Shortcuts.field_eq]
  simp only [field,Shortcuts.field,vertex_eq]

end N18.Radial.Fast.ShortProduct.Couplet
