import N18.Majority.Mesh
import N18.Majority.Geometric7
import N18.Majority.Fees7_0
import N18.Majority.Fees7_1
import N18.Majority.Fees7_2
import N18.Majority.Fees7_3
import N18.Majority.Fees7_4
import N18.Majority.Fees7_5
import N18.Majority.Fees7_6
import N18.Majority.Fees7_7
import N18.Majority.Fees7_8

namespace N18.Majority

def prices7 := [fees7_0,fees7_1,fees7_2,fees7_3,fees7_4,fees7_5,fees7_6,fees7_7,fees7_8]

theorem weights7 : auditMesh grid7 vertices7 prices7 = true := by
  native_decide

#print axioms weights7
end N18.Majority
