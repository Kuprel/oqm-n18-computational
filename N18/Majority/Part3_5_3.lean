import N18.Majority.Catalog3

namespace N18.Majority

def steps3_5_3 := (include_str "input/steps3_5_3")

theorem passed3_5_3 :
    Packet.checkRows law3_5 grid3 fees3_5 steps3_5_3 217 73 = true := by
  native_decide

#print axioms passed3_5_3
end N18.Majority
