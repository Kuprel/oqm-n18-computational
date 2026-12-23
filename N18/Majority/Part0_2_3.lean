import N18.Majority.Catalog0

namespace N18.Majority

def steps0_2_3 := (include_str "input/steps0_2_3")

theorem passed0_2_3 :
    Packet.checkRows law0_2 grid0 fees0_2 steps0_2_3 307 102 = true := by
  native_decide

#print axioms passed0_2_3
end N18.Majority
