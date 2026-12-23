import N18.Majority.Catalog0

namespace N18.Majority

def steps0_2_2 := (include_str "input/steps0_2_2")

theorem passed0_2_2 :
    Packet.checkRows law0_2 grid0 fees0_2 steps0_2_2 204 103 = true := by
  native_decide

#print axioms passed0_2_2
end N18.Majority
