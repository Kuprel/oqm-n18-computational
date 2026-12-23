import N18.Majority.Catalog4

namespace N18.Majority

def steps4_1_2 := (include_str "input/steps4_1_2")

theorem passed4_1_2 :
    Packet.checkRows law4_1 grid4 fees4_1 steps4_1_2 140 70 = true := by
  native_decide

#print axioms passed4_1_2
end N18.Majority
