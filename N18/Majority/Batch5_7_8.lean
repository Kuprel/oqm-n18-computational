import N18.Majority.Catalog5

namespace N18.Majority

def steps5_7_8 := (include_str "input/steps5_7_8")

theorem passed5_7_8 :
    Packet.checkRows law5_7 grid5 fees5_7 steps5_7_8 632 79 = true := by
  native_decide

#print axioms passed5_7_8
end N18.Majority
