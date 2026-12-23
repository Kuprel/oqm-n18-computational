import N18.Majority.Catalog0

namespace N18.Majority

def steps0_0_4 := (include_str "input/steps0_0_4")

theorem passed0_0_4 :
    Packet.checkRows law0_0 grid0 fees0_0 steps0_0_4 409 102 = true := by
  native_decide

#print axioms passed0_0_4
end N18.Majority
