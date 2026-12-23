import N18.Majority.Catalog6

namespace N18.Majority

def steps6_2_13 := (include_str "input/steps6_2_13")

theorem passed6_2_13 :
    Packet.checkRows law6_2 grid6 fees6_2 steps6_2_13 1040 80 = true := by
  native_decide

#print axioms passed6_2_13
end N18.Majority
