import N18.Majority.Catalog3

namespace N18.Majority

def steps3_1_7 := (include_str "input/steps3_1_7")

theorem passed3_1_7 :
    Packet.checkRows law3_1 grid3 fees3_1 steps3_1_7 507 73 = true := by
  native_decide

#print axioms passed3_1_7
end N18.Majority
