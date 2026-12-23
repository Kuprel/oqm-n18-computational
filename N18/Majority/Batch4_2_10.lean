import N18.Majority.Catalog4

namespace N18.Majority

def steps4_2_10 := (include_str "input/steps4_2_10")

theorem passed4_2_10 :
    Packet.checkRows law4_2 grid4 fees4_2 steps4_2_10 700 70 = true := by
  native_decide

#print axioms passed4_2_10
end N18.Majority
