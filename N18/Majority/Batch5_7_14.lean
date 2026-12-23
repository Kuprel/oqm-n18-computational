import N18.Majority.Catalog5

namespace N18.Majority

def steps5_7_14 := (include_str "input/steps5_7_14")

theorem passed5_7_14 :
    Packet.checkRows law5_7 grid5 fees5_7 steps5_7_14 1106 79 = true := by
  native_decide

#print axioms passed5_7_14
end N18.Majority
