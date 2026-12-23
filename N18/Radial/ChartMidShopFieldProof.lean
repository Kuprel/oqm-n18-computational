import N18.Radial.ChartMidShopField
import N18.Radial.ChartMidShopProof

namespace N18.Radial.Fast.ShortProduct.Shop

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem stage_eq (P : ByRow.Values) (spread : Word) (F : Frame)
    (flag : Bool) (A : Anchor) (r y p : Word) (J : Two Couplet.Catalog) :
    stage P spread F flag A r y p J =
      ⟨Retail.stage P spread F flag A r y p J.t,Retail.stage P spread F flag A r y p J.f⟩ := by
  cases flag <;> rfl

theorem vertex_eq : vertex = Retail.vertex := by
  funext W U J K y ny
  simp only [vertex,stage_eq,both_eq,Retail.vertex,Radical.near_eq]
  rfl

theorem fields_eq {r : Fin 13 → ℕ} {c : ℕ} :
    fields (r:=r) (c:=c) = Retail.fields := by
  funext D A b t J
  simp only [fields,vertex_eq,Retail.fields]

theorem fields_correct {r : Fin 13 → ℕ} {c : ℕ} (D : Board r c) (A : Input) (b t : Word)
    (J : Two Joint.Material) :
    fields D A b t (Couplet.prepare J) = Joint.fields D A b t true J := by
  rw [fields_eq,Retail.fields_eq]

end N18.Radial.Fast.ShortProduct.Shop
