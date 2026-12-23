import N18.Majority.Catalog4

namespace N18.Majority

def steps4_8_10 := (include_str "input/steps4_8_10")

theorem passed4_8_10 :
    Packet.checkRows law4_8 grid4 fees4_8 steps4_8_10 700 70 = true := by
  native_decide

#print axioms passed4_8_10
end N18.Majority
