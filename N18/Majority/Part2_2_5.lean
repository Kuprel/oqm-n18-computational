import N18.Majority.Catalog2

namespace N18.Majority

def steps2_2_5 := (include_str "input/steps2_2_5")

theorem passed2_2_5 :
    Packet.checkRows law2_2 grid2 fees2_2 steps2_2_5 406 81 = true := by
  native_decide

#print axioms passed2_2_5
end N18.Majority
