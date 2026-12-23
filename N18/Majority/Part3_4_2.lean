import N18.Majority.Catalog3

namespace N18.Majority

def steps3_4_2 := (include_str "input/steps3_4_2")

theorem passed3_4_2 :
    Packet.checkRows law3_4 grid3 fees3_4 steps3_4_2 145 72 = true := by
  native_decide

#print axioms passed3_4_2
end N18.Majority
