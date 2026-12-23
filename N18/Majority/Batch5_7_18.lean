import N18.Majority.Catalog5

namespace N18.Majority

def steps5_7_18 := (include_str "input/steps5_7_18")

theorem passed5_7_18 :
    Packet.checkRows law5_7 grid5 fees5_7 steps5_7_18 1422 79 = true := by
  native_decide

#print axioms passed5_7_18
end N18.Majority
