import N18.Majority.Mesh
import N18.Majority.Geometric1

namespace N18.Majority

def prices1 := [fees1_0,fees1_1,fees1_2]

theorem weights1 : auditMesh grid1 vertices1 prices1 = true := by
  native_decide

#print axioms weights1
end N18.Majority
