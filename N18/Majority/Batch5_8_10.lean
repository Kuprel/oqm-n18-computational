import N18.Majority.Catalog5

namespace N18.Majority

def steps5_8_10 := (include_str "input/steps5_8_10")

theorem passed5_8_10 :
    Packet.checkRows law5_8 grid5 fees5_8 steps5_8_10 790 79 = true := by
  native_decide

#print axioms passed5_8_10
end N18.Majority
