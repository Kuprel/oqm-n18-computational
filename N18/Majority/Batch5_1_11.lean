import N18.Majority.Catalog5

namespace N18.Majority

def steps5_1_11 := (include_str "input/steps5_1_11")

theorem passed5_1_11 :
    Packet.checkRows law5_1 grid5 fees5_1 steps5_1_11 869 79 = true := by
  native_decide

#print axioms passed5_1_11
end N18.Majority
