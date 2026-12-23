import N18.Majority.Catalog4

namespace N18.Majority

def steps4_6_15 := (include_str "input/steps4_6_15")

theorem passed4_6_15 :
    Packet.checkRows law4_6 grid4 fees4_6 steps4_6_15 1050 70 = true := by
  native_decide

#print axioms passed4_6_15
end N18.Majority
