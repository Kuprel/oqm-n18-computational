import N18.Majority.Catalog4

namespace N18.Majority

def steps4_2_5 := (include_str "input/steps4_2_5")

theorem passed4_2_5 :
    Packet.checkRows law4_2 grid4 fees4_2 steps4_2_5 350 70 = true := by
  native_decide

#print axioms passed4_2_5
end N18.Majority
