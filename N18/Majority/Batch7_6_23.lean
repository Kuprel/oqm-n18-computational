import N18.Majority.Fees7_6

namespace N18.Majority

def steps7_6_23 := (include_str "input/steps7_6_23")

theorem passed7_6_23 :
    Packet.checkTapered (Packet.schedule taper7) law7_6 grid7 fees7_6 steps7_6_23 1506 66 = true := by
  native_decide

#print axioms passed7_6_23
end N18.Majority
