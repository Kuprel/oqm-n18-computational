import N18.Majority.Catalog2

namespace N18.Majority

def steps2_3_3 := (include_str "input/steps2_3_3")

theorem passed2_3_3 :
    Packet.checkRows law2_3 grid2 fees2_3 steps2_3_3 243 82 = true := by
  native_decide

#print axioms passed2_3_3
end N18.Majority
