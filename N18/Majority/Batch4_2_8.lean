import N18.Majority.Catalog4

namespace N18.Majority

def steps4_2_8 := (include_str "input/steps4_2_8")

theorem passed4_2_8 :
    Packet.checkRows law4_2 grid4 fees4_2 steps4_2_8 560 70 = true := by
  native_decide

#print axioms passed4_2_8
end N18.Majority
