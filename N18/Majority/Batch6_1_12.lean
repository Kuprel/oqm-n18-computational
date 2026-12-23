import N18.Majority.Catalog6

namespace N18.Majority

def steps6_1_12 := (include_str "input/steps6_1_12")

theorem passed6_1_12 :
    Packet.checkRows law6_1 grid6 fees6_1 steps6_1_12 960 80 = true := by
  native_decide

#print axioms passed6_1_12
end N18.Majority
