import N18.Majority.Catalog4

namespace N18.Majority

def steps4_5_16 := (include_str "input/steps4_5_16")

theorem passed4_5_16 :
    Packet.checkRows law4_5 grid4 fees4_5 steps4_5_16 1120 70 = true := by
  native_decide

#print axioms passed4_5_16
end N18.Majority
