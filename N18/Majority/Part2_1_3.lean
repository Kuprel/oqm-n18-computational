import N18.Majority.Catalog2

namespace N18.Majority

def steps2_1_3 := (include_str "input/steps2_1_3")

theorem passed2_1_3 :
    Packet.checkRows law2_1 grid2 fees2_1 steps2_1_3 243 82 = true := by
  native_decide

#print axioms passed2_1_3
end N18.Majority
