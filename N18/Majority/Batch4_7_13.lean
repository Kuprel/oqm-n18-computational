import N18.Majority.Catalog4

namespace N18.Majority

def steps4_7_13 := (include_str "input/steps4_7_13")

theorem passed4_7_13 :
    Packet.checkRows law4_7 grid4 fees4_7 steps4_7_13 910 70 = true := by
  native_decide

#print axioms passed4_7_13
end N18.Majority
