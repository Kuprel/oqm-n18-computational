import N18.Majority.Catalog2

namespace N18.Majority

def steps2_4_5 := (include_str "input/steps2_4_5")

theorem passed2_4_5 :
    Packet.checkRows law2_4 grid2 fees2_4 steps2_4_5 406 81 = true := by
  native_decide

#print axioms passed2_4_5
end N18.Majority
