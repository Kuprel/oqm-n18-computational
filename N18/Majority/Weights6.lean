import N18.Majority.Mesh
import N18.Majority.Geometric6

namespace N18.Majority

def prices6 := [fees6_0,fees6_1,fees6_2]

theorem weights6 : auditMesh grid6 vertices6 prices6 = true := by
  native_decide

#print axioms weights6
end N18.Majority
