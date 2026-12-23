import N18.Majority.Catalog2

namespace N18.Majority

def steps2_1_5 := (include_str "input/steps2_1_5")

theorem passed2_1_5 :
    Packet.checkRows law2_1 grid2 fees2_1 steps2_1_5 406 81 = true := by
  native_decide

#print axioms passed2_1_5
end N18.Majority
