import N18.Majority.Catalog5

namespace N18.Majority

def steps5_6_16 := (include_str "input/steps5_6_16")

theorem passed5_6_16 :
    Packet.checkRows law5_6 grid5 fees5_6 steps5_6_16 1264 79 = true := by
  native_decide

#print axioms passed5_6_16
end N18.Majority
