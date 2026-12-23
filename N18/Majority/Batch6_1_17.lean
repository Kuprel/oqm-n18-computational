import N18.Majority.Catalog6

namespace N18.Majority

def steps6_1_17 := (include_str "input/steps6_1_17")

theorem passed6_1_17 :
    Packet.checkRows law6_1 grid6 fees6_1 steps6_1_17 1360 80 = true := by
  native_decide

#print axioms passed6_1_17
end N18.Majority
