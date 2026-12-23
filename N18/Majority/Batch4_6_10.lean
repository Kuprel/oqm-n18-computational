import N18.Majority.Catalog4

namespace N18.Majority

def steps4_6_10 := (include_str "input/steps4_6_10")

theorem passed4_6_10 :
    Packet.checkRows law4_6 grid4 fees4_6 steps4_6_10 700 70 = true := by
  native_decide

#print axioms passed4_6_10
end N18.Majority
