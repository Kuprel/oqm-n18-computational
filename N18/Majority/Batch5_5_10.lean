import N18.Majority.Catalog5

namespace N18.Majority

def steps5_5_10 := (include_str "input/steps5_5_10")

theorem passed5_5_10 :
    Packet.checkRows law5_5 grid5 fees5_5 steps5_5_10 790 79 = true := by
  native_decide

#print axioms passed5_5_10
end N18.Majority
