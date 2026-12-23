import N18.Majority.Catalog3

namespace N18.Majority

def steps3_2_3 := (include_str "input/steps3_2_3")

theorem passed3_2_3 :
    Packet.checkRows law3_2 grid3 fees3_2 steps3_2_3 217 73 = true := by
  native_decide

#print axioms passed3_2_3
end N18.Majority
