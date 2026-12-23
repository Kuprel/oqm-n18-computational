import N18.Majority.Catalog5

namespace N18.Majority

def steps5_5_14 := (include_str "input/steps5_5_14")

theorem passed5_5_14 :
    Packet.checkRows law5_5 grid5 fees5_5 steps5_5_14 1106 79 = true := by
  native_decide

#print axioms passed5_5_14
end N18.Majority
