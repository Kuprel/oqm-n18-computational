import N18.Majority.Catalog5

namespace N18.Majority

def steps5_1_5 := (include_str "input/steps5_1_5")

theorem passed5_1_5 :
    Packet.checkRows law5_1 grid5 fees5_1 steps5_1_5 395 79 = true := by
  native_decide

#print axioms passed5_1_5
end N18.Majority
