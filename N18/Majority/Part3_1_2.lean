import N18.Majority.Catalog3

namespace N18.Majority

def steps3_1_2 := (include_str "input/steps3_1_2")

theorem passed3_1_2 :
    Packet.checkRows law3_1 grid3 fees3_1 steps3_1_2 145 72 = true := by
  native_decide

#print axioms passed3_1_2
end N18.Majority
