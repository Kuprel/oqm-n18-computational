import N18.Majority.Catalog2

namespace N18.Majority

def steps2_2_4 := (include_str "input/steps2_2_4")

theorem passed2_2_4 :
    Packet.checkRows law2_2 grid2 fees2_2 steps2_2_4 325 81 = true := by
  native_decide

#print axioms passed2_2_4
end N18.Majority
