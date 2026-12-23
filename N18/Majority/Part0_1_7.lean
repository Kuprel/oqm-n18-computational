import N18.Majority.Catalog0

namespace N18.Majority

def steps0_1_7 := (include_str "input/steps0_1_7")

theorem passed0_1_7 :
    Packet.checkRows law0_1 grid0 fees0_1 steps0_1_7 716 103 = true := by
  native_decide

#print axioms passed0_1_7
end N18.Majority
