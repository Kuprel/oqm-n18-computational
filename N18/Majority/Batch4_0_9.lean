import N18.Majority.Catalog4

namespace N18.Majority

def steps4_0_9 := (include_str "input/steps4_0_9")

theorem passed4_0_9 :
    Packet.checkRows law4_0 grid4 fees4_0 steps4_0_9 630 70 = true := by
  native_decide

#print axioms passed4_0_9
end N18.Majority
