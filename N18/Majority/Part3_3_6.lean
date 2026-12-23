import N18.Majority.Catalog3

namespace N18.Majority

def steps3_3_6 := (include_str "input/steps3_3_6")

theorem passed3_3_6 :
    Packet.checkRows law3_3 grid3 fees3_3 steps3_3_6 435 72 = true := by
  native_decide

#print axioms passed3_3_6
end N18.Majority
