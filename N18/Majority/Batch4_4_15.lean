import N18.Majority.Catalog4

namespace N18.Majority

def steps4_4_15 := (include_str "input/steps4_4_15")

theorem passed4_4_15 :
    Packet.checkRows law4_4 grid4 fees4_4 steps4_4_15 1050 70 = true := by
  native_decide

#print axioms passed4_4_15
end N18.Majority
