import N18.Majority.Catalog4

namespace N18.Majority

def steps4_0_8 := (include_str "input/steps4_0_8")

theorem passed4_0_8 :
    Packet.checkRows law4_0 grid4 fees4_0 steps4_0_8 560 70 = true := by
  native_decide

#print axioms passed4_0_8
end N18.Majority
