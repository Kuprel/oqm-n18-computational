import N18.Majority.Catalog4

namespace N18.Majority

def steps4_2_12 := (include_str "input/steps4_2_12")

theorem passed4_2_12 :
    Packet.checkRows law4_2 grid4 fees4_2 steps4_2_12 840 70 = true := by
  native_decide

#print axioms passed4_2_12
end N18.Majority
