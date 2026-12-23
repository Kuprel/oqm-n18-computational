import N18.Majority.Catalog0

namespace N18.Majority

def steps0_1_5 := (include_str "input/steps0_1_5")

theorem passed0_1_5 :
    Packet.checkRows law0_1 grid0 fees0_1 steps0_1_5 511 103 = true := by
  native_decide

#print axioms passed0_1_5
end N18.Majority
