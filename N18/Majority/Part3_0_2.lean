import N18.Majority.Catalog3

namespace N18.Majority

def steps3_0_2 := (include_str "input/steps3_0_2")

theorem passed3_0_2 :
    Packet.checkRows law3_0 grid3 fees3_0 steps3_0_2 145 72 = true := by
  native_decide

#print axioms passed3_0_2
end N18.Majority
