import N18.Majority.Catalog0

namespace N18.Majority

def steps0_2_6 := (include_str "input/steps0_2_6")

theorem passed0_2_6 :
    Packet.checkRows law0_2 grid0 fees0_2 steps0_2_6 614 102 = true := by
  native_decide

#print axioms passed0_2_6
end N18.Majority
