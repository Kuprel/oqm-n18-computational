import N18.Majority.Fees7_0

namespace N18.Majority

def steps7_0_23 := (include_str "input/steps7_0_23")

theorem passed7_0_23 :
    Packet.checkTapered (Packet.schedule taper7) law7_0 grid7 fees7_0 steps7_0_23 1506 66 = true := by
  native_decide

#print axioms passed7_0_23
end N18.Majority
