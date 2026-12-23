import N18.Majority.Catalog4

namespace N18.Majority

def steps4_5_7 := (include_str "input/steps4_5_7")

theorem passed4_5_7 :
    Packet.checkRows law4_5 grid4 fees4_5 steps4_5_7 490 70 = true := by
  native_decide

#print axioms passed4_5_7
end N18.Majority
