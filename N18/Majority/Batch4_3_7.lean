import N18.Majority.Catalog4

namespace N18.Majority

def steps4_3_7 := (include_str "input/steps4_3_7")

theorem passed4_3_7 :
    Packet.checkRows law4_3 grid4 fees4_3 steps4_3_7 490 70 = true := by
  native_decide

#print axioms passed4_3_7
end N18.Majority
