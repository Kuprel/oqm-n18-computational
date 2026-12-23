import N18.Majority.Catalog3

namespace N18.Majority

def steps3_5_0 := (include_str "input/steps3_5_0")

theorem passed3_5_0 :
    Packet.checkRows law3_5 grid3 fees3_5 steps3_5_0 0 72 = true := by
  native_decide

#print axioms passed3_5_0
end N18.Majority
