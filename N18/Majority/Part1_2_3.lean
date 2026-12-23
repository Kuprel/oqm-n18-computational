import N18.Majority.Catalog1

namespace N18.Majority

def steps1_2_3 := (include_str "input/steps1_2_3")

theorem passed1_2_3 :
    Packet.checkRows law1_2 grid1 fees1_2 steps1_2_3 275 92 = true := by
  native_decide

#print axioms passed1_2_3
end N18.Majority
