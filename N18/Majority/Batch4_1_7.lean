import N18.Majority.Catalog4

namespace N18.Majority

def steps4_1_7 := (include_str "input/steps4_1_7")

theorem passed4_1_7 :
    Packet.checkRows law4_1 grid4 fees4_1 steps4_1_7 490 70 = true := by
  native_decide

#print axioms passed4_1_7
end N18.Majority
