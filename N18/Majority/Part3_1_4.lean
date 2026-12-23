import N18.Majority.Catalog3

namespace N18.Majority

def steps3_1_4 := (include_str "input/steps3_1_4")

theorem passed3_1_4 :
    Packet.checkRows law3_1 grid3 fees3_1 steps3_1_4 290 72 = true := by
  native_decide

#print axioms passed3_1_4
end N18.Majority
