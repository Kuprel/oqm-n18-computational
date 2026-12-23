import N18.Majority.Catalog3

namespace N18.Majority

def steps3_2_4 := (include_str "input/steps3_2_4")

theorem passed3_2_4 :
    Packet.checkRows law3_2 grid3 fees3_2 steps3_2_4 290 72 = true := by
  native_decide

#print axioms passed3_2_4
end N18.Majority
