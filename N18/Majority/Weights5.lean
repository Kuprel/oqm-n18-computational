import N18.Majority.Mesh
import N18.Majority.Geometric5

namespace N18.Majority

def prices5 := [fees5_0,fees5_1,fees5_2,fees5_3,fees5_4,fees5_5,fees5_6,fees5_7,fees5_8]

theorem weights5 : auditMesh grid5 vertices5 prices5 = true := by
  native_decide

#print axioms weights5
end N18.Majority
