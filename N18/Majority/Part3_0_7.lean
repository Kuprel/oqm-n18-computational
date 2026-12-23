import N18.Majority.Catalog3

namespace N18.Majority

def steps3_0_7 := (include_str "input/steps3_0_7")

theorem passed3_0_7 :
    Packet.checkRows law3_0 grid3 fees3_0 steps3_0_7 507 73 = true := by
  native_decide

#print axioms passed3_0_7
end N18.Majority
