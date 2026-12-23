import N18.Majority.Catalog3

namespace N18.Majority

def steps3_3_4 := (include_str "input/steps3_3_4")

theorem passed3_3_4 :
    Packet.checkRows law3_3 grid3 fees3_3 steps3_3_4 290 72 = true := by
  native_decide

#print axioms passed3_3_4
end N18.Majority
