import N18.Majority.Catalog6

namespace N18.Majority

def steps6_0_18 := (include_str "input/steps6_0_18")

theorem passed6_0_18 :
    Packet.checkRows law6_0 grid6 fees6_0 steps6_0_18 1440 80 = true := by
  native_decide

#print axioms passed6_0_18
end N18.Majority
