import N18.Majority.Catalog5

namespace N18.Majority

def steps5_0_16 := (include_str "input/steps5_0_16")

theorem passed5_0_16 :
    Packet.checkRows law5_0 grid5 fees5_0 steps5_0_16 1264 79 = true := by
  native_decide

#print axioms passed5_0_16
end N18.Majority
