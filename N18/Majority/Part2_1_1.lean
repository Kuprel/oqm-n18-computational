import N18.Majority.Catalog2

namespace N18.Majority

def steps2_1_1 := (include_str "input/steps2_1_1")

theorem passed2_1_1 :
    Packet.checkRows law2_1 grid2 fees2_1 steps2_1_1 81 81 = true := by
  native_decide

#print axioms passed2_1_1
end N18.Majority
