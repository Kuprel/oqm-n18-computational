import N18.Majority.Catalog3

namespace N18.Majority

def steps3_3_5 := (include_str "input/steps3_3_5")

theorem passed3_3_5 :
    Packet.checkRows law3_3 grid3 fees3_3 steps3_3_5 362 73 = true := by
  native_decide

#print axioms passed3_3_5
end N18.Majority
