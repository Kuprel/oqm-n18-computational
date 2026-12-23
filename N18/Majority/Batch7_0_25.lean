import N18.Majority.Fees7_0

namespace N18.Majority

def steps7_0_25 := (include_str "input/steps7_0_25")

theorem passed7_0_25 :
    Packet.checkTapered (Packet.schedule taper7) law7_0 grid7 fees7_0 steps7_0_25 1637 66 = true := by
  native_decide

#print axioms passed7_0_25
end N18.Majority
