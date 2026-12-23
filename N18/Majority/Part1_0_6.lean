import N18.Majority.Catalog1

namespace N18.Majority

def steps1_0_6 := (include_str "input/steps1_0_6")

theorem passed1_0_6 :
    Packet.checkRows law1_0 grid1 fees1_0 steps1_0_6 551 92 = true := by
  native_decide

#print axioms passed1_0_6
end N18.Majority
