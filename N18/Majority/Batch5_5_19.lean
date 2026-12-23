import N18.Majority.Catalog5

namespace N18.Majority

def steps5_5_19 := (include_str "input/steps5_5_19")

theorem passed5_5_19 :
    Packet.checkRows law5_5 grid5 fees5_5 steps5_5_19 1501 79 = true := by
  native_decide

#print axioms passed5_5_19
end N18.Majority
