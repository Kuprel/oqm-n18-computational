import N18.Majority.Catalog5

namespace N18.Majority

def steps5_3_9 := (include_str "input/steps5_3_9")

theorem passed5_3_9 :
    Packet.checkRows law5_3 grid5 fees5_3 steps5_3_9 711 79 = true := by
  native_decide

#print axioms passed5_3_9
end N18.Majority
