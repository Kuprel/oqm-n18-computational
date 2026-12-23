import N18.Majority.Catalog4

namespace N18.Majority

def steps4_0_6 := (include_str "input/steps4_0_6")

theorem passed4_0_6 :
    Packet.checkRows law4_0 grid4 fees4_0 steps4_0_6 420 70 = true := by
  native_decide

#print axioms passed4_0_6
end N18.Majority
