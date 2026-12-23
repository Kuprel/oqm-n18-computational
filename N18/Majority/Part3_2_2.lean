import N18.Majority.Catalog3

namespace N18.Majority

def steps3_2_2 := (include_str "input/steps3_2_2")

theorem passed3_2_2 :
    Packet.checkRows law3_2 grid3 fees3_2 steps3_2_2 145 72 = true := by
  native_decide

#print axioms passed3_2_2
end N18.Majority
