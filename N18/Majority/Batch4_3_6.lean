import N18.Majority.Catalog4

namespace N18.Majority

def steps4_3_6 := (include_str "input/steps4_3_6")

theorem passed4_3_6 :
    Packet.checkRows law4_3 grid4 fees4_3 steps4_3_6 420 70 = true := by
  native_decide

#print axioms passed4_3_6
end N18.Majority
