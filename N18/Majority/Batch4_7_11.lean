import N18.Majority.Catalog4

namespace N18.Majority

def steps4_7_11 := (include_str "input/steps4_7_11")

theorem passed4_7_11 :
    Packet.checkRows law4_7 grid4 fees4_7 steps4_7_11 770 70 = true := by
  native_decide

#print axioms passed4_7_11
end N18.Majority
