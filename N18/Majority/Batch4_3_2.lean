import N18.Majority.Catalog4

namespace N18.Majority

def steps4_3_2 := (include_str "input/steps4_3_2")

theorem passed4_3_2 :
    Packet.checkRows law4_3 grid4 fees4_3 steps4_3_2 140 70 = true := by
  native_decide

#print axioms passed4_3_2
end N18.Majority
