import N18.Majority.Catalog3

namespace N18.Majority

def steps3_5_5 := (include_str "input/steps3_5_5")

theorem passed3_5_5 :
    Packet.checkRows law3_5 grid3 fees3_5 steps3_5_5 362 73 = true := by
  native_decide

#print axioms passed3_5_5
end N18.Majority
