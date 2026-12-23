import N18.Majority.Catalog0

namespace N18.Majority

def steps0_0_3 := (include_str "input/steps0_0_3")

theorem passed0_0_3 :
    Packet.checkRows law0_0 grid0 fees0_0 steps0_0_3 307 102 = true := by
  native_decide

#print axioms passed0_0_3
end N18.Majority
