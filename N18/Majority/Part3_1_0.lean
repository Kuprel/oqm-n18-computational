import N18.Majority.Catalog3

namespace N18.Majority

def steps3_1_0 := (include_str "input/steps3_1_0")

theorem passed3_1_0 :
    Packet.checkRows law3_1 grid3 fees3_1 steps3_1_0 0 72 = true := by
  native_decide

#print axioms passed3_1_0
end N18.Majority
