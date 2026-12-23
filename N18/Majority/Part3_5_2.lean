import N18.Majority.Catalog3

namespace N18.Majority

def steps3_5_2 := (include_str "input/steps3_5_2")

theorem passed3_5_2 :
    Packet.checkRows law3_5 grid3 fees3_5 steps3_5_2 145 72 = true := by
  native_decide

#print axioms passed3_5_2
end N18.Majority
