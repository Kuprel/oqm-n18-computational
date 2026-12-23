import N18.Majority.Catalog4

namespace N18.Majority

def steps4_3_11 := (include_str "input/steps4_3_11")

theorem passed4_3_11 :
    Packet.checkRows law4_3 grid4 fees4_3 steps4_3_11 770 70 = true := by
  native_decide

#print axioms passed4_3_11
end N18.Majority
