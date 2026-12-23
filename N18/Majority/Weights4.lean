import N18.Majority.Mesh
import N18.Majority.Geometric4

namespace N18.Majority

def prices4 := [fees4_0,fees4_1,fees4_2,fees4_3,fees4_4,fees4_5,fees4_6,fees4_7,fees4_8]

theorem weights4 : auditMesh grid4 vertices4 prices4 = true := by
  native_decide

#print axioms weights4
end N18.Majority
