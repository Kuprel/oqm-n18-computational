import N18.Majority.Catalog2

namespace N18.Majority

def steps2_3_1 := (include_str "input/steps2_3_1")

theorem passed2_3_1 :
    Packet.checkRows law2_3 grid2 fees2_3 steps2_3_1 81 81 = true := by
  native_decide

#print axioms passed2_3_1
end N18.Majority
