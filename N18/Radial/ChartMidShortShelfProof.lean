import N18.Radial.ChartMidShortShelf
import N18.Radial.ChartMidRackFieldProof
import N18.Radial.ChartMidShortHornerProof

namespace N18.Radial.Fast.ShortProduct.ShortShelf

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem direct_eq : direct = Canopy.direct := by
  funext l neg x z u
  simp only [direct,Canopy.direct,ShortHorner.value_eq]

theorem first_eq : first = Canopy.first := by
  funext l x z u
  simp only [first,direct_eq,Canopy.first]

theorem stage_eq : stage = Rack.stage := by
  funext P spread F flag A r y p J
  simp only [stage,first_eq,Rack.stage]

theorem vertex_eq : vertex = Rack.vertex := by
  funext W U J K y ny
  simp only [vertex,stage_eq,Rack.vertex]

theorem fields_eq {r : Fin 13 → ℕ} {c : ℕ} :
    fields (r:=r) (c:=c) = Rack.fields := by
  funext D A b t J
  simp only [fields,vertex_eq,Rack.fields]

theorem fields_correct {r : Fin 13 → ℕ} {c : ℕ} (D : Board r c) (A : Input) (b t : Word)
    (J : Two Joint.Material) :
    fields D A b t (Rack.prepare (Couplet.prepare J)) = Joint.fields D A b t true J := by
  rw [fields_eq,Rack.fields_correct]

end N18.Radial.Fast.ShortProduct.ShortShelf
