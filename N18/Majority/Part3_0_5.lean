import N18.Majority.Catalog3

namespace N18.Majority

def steps3_0_5 := (include_str "input/steps3_0_5")

theorem passed3_0_5 :
    Packet.checkRows law3_0 grid3 fees3_0 steps3_0_5 362 73 = true := by
  native_decide

#print axioms passed3_0_5
end N18.Majority
