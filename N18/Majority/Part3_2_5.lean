import N18.Majority.Catalog3

namespace N18.Majority

def steps3_2_5 := (include_str "input/steps3_2_5")

theorem passed3_2_5 :
    Packet.checkRows law3_2 grid3 fees3_2 steps3_2_5 362 73 = true := by
  native_decide

#print axioms passed3_2_5
end N18.Majority
