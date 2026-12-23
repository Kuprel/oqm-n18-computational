import N18.Majority.Catalog3

namespace N18.Majority

def steps3_4_6 := (include_str "input/steps3_4_6")

theorem passed3_4_6 :
    Packet.checkRows law3_4 grid3 fees3_4 steps3_4_6 435 72 = true := by
  native_decide

#print axioms passed3_4_6
end N18.Majority
