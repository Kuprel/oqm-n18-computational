import N18.Majority.Catalog5

namespace N18.Majority

def steps5_8_16 := (include_str "input/steps5_8_16")

theorem passed5_8_16 :
    Packet.checkRows law5_8 grid5 fees5_8 steps5_8_16 1264 79 = true := by
  native_decide

#print axioms passed5_8_16
end N18.Majority
