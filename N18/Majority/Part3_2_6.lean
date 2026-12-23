import N18.Majority.Catalog3

namespace N18.Majority

def steps3_2_6 := (include_str "input/steps3_2_6")

theorem passed3_2_6 :
    Packet.checkRows law3_2 grid3 fees3_2 steps3_2_6 435 72 = true := by
  native_decide

#print axioms passed3_2_6
end N18.Majority
