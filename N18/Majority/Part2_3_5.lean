import N18.Majority.Catalog2

namespace N18.Majority

def steps2_3_5 := (include_str "input/steps2_3_5")

theorem passed2_3_5 :
    Packet.checkRows law2_3 grid2 fees2_3 steps2_3_5 406 81 = true := by
  native_decide

#print axioms passed2_3_5
end N18.Majority
