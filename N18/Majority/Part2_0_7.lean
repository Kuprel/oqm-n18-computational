import N18.Majority.Catalog2

namespace N18.Majority

def steps2_0_7 := (include_str "input/steps2_0_7")

theorem passed2_0_7 :
    Packet.checkRows law2_0 grid2 fees2_0 steps2_0_7 568 82 = true := by
  native_decide

#print axioms passed2_0_7
end N18.Majority
