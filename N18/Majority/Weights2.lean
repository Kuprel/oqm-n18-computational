import N18.Majority.Mesh
import N18.Majority.Geometric2

namespace N18.Majority

def prices2 := [fees2_0,fees2_1,fees2_2,fees2_3,fees2_4]

theorem weights2 : auditMesh grid2 vertices2 prices2 = true := by
  native_decide

#print axioms weights2
end N18.Majority
