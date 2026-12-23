import N18.Majority.Catalog4

namespace N18.Majority

def steps4_6_8 := (include_str "input/steps4_6_8")

theorem passed4_6_8 :
    Packet.checkRows law4_6 grid4 fees4_6 steps4_6_8 560 70 = true := by
  native_decide

#print axioms passed4_6_8
end N18.Majority
