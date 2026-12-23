import N18.Majority.Catalog5

namespace N18.Majority

def steps5_2_16 := (include_str "input/steps5_2_16")

theorem passed5_2_16 :
    Packet.checkRows law5_2 grid5 fees5_2 steps5_2_16 1264 79 = true := by
  native_decide

#print axioms passed5_2_16
end N18.Majority
