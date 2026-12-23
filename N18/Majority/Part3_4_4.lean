import N18.Majority.Catalog3

namespace N18.Majority

def steps3_4_4 := (include_str "input/steps3_4_4")

theorem passed3_4_4 :
    Packet.checkRows law3_4 grid3 fees3_4 steps3_4_4 290 72 = true := by
  native_decide

#print axioms passed3_4_4
end N18.Majority
