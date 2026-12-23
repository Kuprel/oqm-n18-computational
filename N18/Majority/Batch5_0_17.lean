import N18.Majority.Catalog5

namespace N18.Majority

def steps5_0_17 := (include_str "input/steps5_0_17")

theorem passed5_0_17 :
    Packet.checkRows law5_0 grid5 fees5_0 steps5_0_17 1343 79 = true := by
  native_decide

#print axioms passed5_0_17
end N18.Majority
