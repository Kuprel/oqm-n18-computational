import N18.Majority.Catalog5

namespace N18.Majority

def steps5_0_14 := (include_str "input/steps5_0_14")

theorem passed5_0_14 :
    Packet.checkRows law5_0 grid5 fees5_0 steps5_0_14 1106 79 = true := by
  native_decide

#print axioms passed5_0_14
end N18.Majority
