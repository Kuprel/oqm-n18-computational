import N18.Majority.Catalog2

namespace N18.Majority

def steps2_1_7 := (include_str "input/steps2_1_7")

theorem passed2_1_7 :
    Packet.checkRows law2_1 grid2 fees2_1 steps2_1_7 568 82 = true := by
  native_decide

#print axioms passed2_1_7
end N18.Majority
