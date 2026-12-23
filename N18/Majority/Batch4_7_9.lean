import N18.Majority.Catalog4

namespace N18.Majority

def steps4_7_9 := (include_str "input/steps4_7_9")

theorem passed4_7_9 :
    Packet.checkRows law4_7 grid4 fees4_7 steps4_7_9 630 70 = true := by
  native_decide

#print axioms passed4_7_9
end N18.Majority
