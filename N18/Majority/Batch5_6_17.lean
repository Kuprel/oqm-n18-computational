import N18.Majority.Catalog5

namespace N18.Majority

def steps5_6_17 := (include_str "input/steps5_6_17")

theorem passed5_6_17 :
    Packet.checkRows law5_6 grid5 fees5_6 steps5_6_17 1343 79 = true := by
  native_decide

#print axioms passed5_6_17
end N18.Majority
