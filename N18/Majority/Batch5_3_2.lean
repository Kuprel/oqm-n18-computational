import N18.Majority.Catalog5

namespace N18.Majority

def steps5_3_2 := (include_str "input/steps5_3_2")

theorem passed5_3_2 :
    Packet.checkRows law5_3 grid5 fees5_3 steps5_3_2 158 79 = true := by
  native_decide

#print axioms passed5_3_2
end N18.Majority
