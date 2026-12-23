import N18.Majority.Catalog3

namespace N18.Majority

def steps3_0_4 := (include_str "input/steps3_0_4")

theorem passed3_0_4 :
    Packet.checkRows law3_0 grid3 fees3_0 steps3_0_4 290 72 = true := by
  native_decide

#print axioms passed3_0_4
end N18.Majority
