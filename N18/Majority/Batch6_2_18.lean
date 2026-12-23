import N18.Majority.Catalog6

namespace N18.Majority

def steps6_2_18 := (include_str "input/steps6_2_18")

theorem passed6_2_18 :
    Packet.checkRows law6_2 grid6 fees6_2 steps6_2_18 1440 80 = true := by
  native_decide

#print axioms passed6_2_18
end N18.Majority
