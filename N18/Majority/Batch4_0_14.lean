import N18.Majority.Catalog4

namespace N18.Majority

def steps4_0_14 := (include_str "input/steps4_0_14")

theorem passed4_0_14 :
    Packet.checkRows law4_0 grid4 fees4_0 steps4_0_14 980 70 = true := by
  native_decide

#print axioms passed4_0_14
end N18.Majority
