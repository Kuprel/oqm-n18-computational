import N18.Majority.Catalog4

namespace N18.Majority

def steps4_6_16 := (include_str "input/steps4_6_16")

theorem passed4_6_16 :
    Packet.checkRows law4_6 grid4 fees4_6 steps4_6_16 1120 70 = true := by
  native_decide

#print axioms passed4_6_16
end N18.Majority
