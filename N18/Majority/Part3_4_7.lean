import N18.Majority.Catalog3

namespace N18.Majority

def steps3_4_7 := (include_str "input/steps3_4_7")

theorem passed3_4_7 :
    Packet.checkRows law3_4 grid3 fees3_4 steps3_4_7 507 73 = true := by
  native_decide

#print axioms passed3_4_7
end N18.Majority
