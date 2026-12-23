import N18.Majority.Catalog5

namespace N18.Majority

def steps5_7_0 := (include_str "input/steps5_7_0")

theorem passed5_7_0 :
    Packet.checkRows law5_7 grid5 fees5_7 steps5_7_0 0 79 = true := by
  native_decide

#print axioms passed5_7_0
end N18.Majority
