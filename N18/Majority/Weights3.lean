import N18.Majority.Mesh
import N18.Majority.Geometric3

namespace N18.Majority

def prices3 := [fees3_0,fees3_1,fees3_2,fees3_3,fees3_4,fees3_5]

theorem weights3 : auditMesh grid3 vertices3 prices3 = true := by
  native_decide

#print axioms weights3
end N18.Majority
