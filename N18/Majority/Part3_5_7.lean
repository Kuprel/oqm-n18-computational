import N18.Majority.Catalog3

namespace N18.Majority

def steps3_5_7 := (include_str "input/steps3_5_7")

theorem passed3_5_7 :
    Packet.checkRows law3_5 grid3 fees3_5 steps3_5_7 507 73 = true := by
  native_decide

#print axioms passed3_5_7
end N18.Majority
