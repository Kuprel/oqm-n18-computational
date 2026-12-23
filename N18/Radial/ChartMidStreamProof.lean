import N18.Radial.ChartMidStream
import N18.Radial.ChartMidLeafPathProof

namespace N18.Radial.Fast.ShortProduct.Shortcuts

theorem clip_net (s : Bool) (x : Corners) : net s (clip x) = Charges.net s x := by
  simp only [net,clip,Charges.net,precalc,Fast.save4_ok]

theorem tensor_eq (d : Sparse.Motion) (B : Triple Partials) (z u : Word) :
    Fused.tensor d B (bounds B z u) = Fused.tensor d B (Fused.bounds B z u) := by
  rfl

theorem precalc_diag (e : Four Word) (f : Matrix) : precalc (diagWith e f) = e := by
  simp only [precalc,diagWith,if_true]
  rfl

theorem stage_eq (F : Frame) (flag : Bool) (A : Anchor) (r y p : Word) (a : Joint.Material) :
    stage F flag A r y p a = clip (Joint.stage true F flag A r y p a) := by
  cases flag
  · rfl
  · simp only [stage,Joint.stage,Banks.ceiling,if_true,clip,precalc_diag,
      first_eq,second_eq,tensor_eq]

theorem vertex_eq : vertex = Joint.vertex := by
  funext U J K y ny
  simp only [vertex,Joint.vertex,Joint.entries,Fast.save2_ok,stage_eq,clip_net]

theorem field_eq {r : Fin 13 → ℕ} {c : ℕ} : field (r:=r) (c:=c) = Joint.field := by
  funext D A b t J
  simp only [field,Joint.field,vertex_eq]

end N18.Radial.Fast.ShortProduct.Shortcuts
