import N18.Majority.Catalog5

namespace N18.Majority

def steps5_4_16 := (include_str "input/steps5_4_16")

theorem passed5_4_16 :
    Packet.checkRows law5_4 grid5 fees5_4 steps5_4_16 1264 79 = true := by
  native_decide

#print axioms passed5_4_16
end N18.Majority
