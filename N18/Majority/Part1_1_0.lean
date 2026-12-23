import N18.Majority.Catalog1

namespace N18.Majority

def steps1_1_0 := (include_str "input/steps1_1_0")

theorem passed1_1_0 :
    Packet.checkRows law1_1 grid1 fees1_1 steps1_1_0 0 91 = true := by
  native_decide

#print axioms passed1_1_0
end N18.Majority
