import N18.Majority.Catalog4

namespace N18.Majority

def steps4_8_8 := (include_str "input/steps4_8_8")

theorem passed4_8_8 :
    Packet.checkRows law4_8 grid4 fees4_8 steps4_8_8 560 70 = true := by
  native_decide

#print axioms passed4_8_8
end N18.Majority
