import N18.Majority.Catalog4

namespace N18.Majority

def steps4_7_3 := (include_str "input/steps4_7_3")

theorem passed4_7_3 :
    Packet.checkRows law4_7 grid4 fees4_7 steps4_7_3 210 70 = true := by
  native_decide

#print axioms passed4_7_3
end N18.Majority
