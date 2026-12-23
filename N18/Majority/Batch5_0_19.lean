import N18.Majority.Catalog5

namespace N18.Majority

def steps5_0_19 := (include_str "input/steps5_0_19")

theorem passed5_0_19 :
    Packet.checkRows law5_0 grid5 fees5_0 steps5_0_19 1501 79 = true := by
  native_decide

#print axioms passed5_0_19
end N18.Majority
