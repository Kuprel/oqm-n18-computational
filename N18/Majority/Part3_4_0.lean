import N18.Majority.Catalog3

namespace N18.Majority

def steps3_4_0 := (include_str "input/steps3_4_0")

theorem passed3_4_0 :
    Packet.checkRows law3_4 grid3 fees3_4 steps3_4_0 0 72 = true := by
  native_decide

#print axioms passed3_4_0
end N18.Majority
