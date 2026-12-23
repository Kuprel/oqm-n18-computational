import N18.Majority.Catalog5

namespace N18.Majority

def steps5_0_11 := (include_str "input/steps5_0_11")

theorem passed5_0_11 :
    Packet.checkRows law5_0 grid5 fees5_0 steps5_0_11 869 79 = true := by
  native_decide

#print axioms passed5_0_11
end N18.Majority
