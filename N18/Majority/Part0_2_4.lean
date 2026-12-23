import N18.Majority.Catalog0

namespace N18.Majority

def steps0_2_4 := (include_str "input/steps0_2_4")

theorem passed0_2_4 :
    Packet.checkRows law0_2 grid0 fees0_2 steps0_2_4 409 102 = true := by
  native_decide

#print axioms passed0_2_4
end N18.Majority
