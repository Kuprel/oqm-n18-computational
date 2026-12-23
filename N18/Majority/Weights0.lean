import N18.Majority.Mesh
import N18.Majority.Geometric0

namespace N18.Majority

def prices0 := [fees0_0,fees0_1,fees0_2]

theorem weights0 : auditMesh grid0 vertices0 prices0 = true := by
  native_decide

#print axioms weights0
end N18.Majority
