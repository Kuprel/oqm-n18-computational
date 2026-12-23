import N18.Majority.Catalog2

namespace N18.Majority

def steps2_3_0 := (include_str "input/steps2_3_0")

theorem passed2_3_0 :
    Packet.checkRows law2_3 grid2 fees2_3 steps2_3_0 0 81 = true := by
  native_decide

#print axioms passed2_3_0
end N18.Majority
