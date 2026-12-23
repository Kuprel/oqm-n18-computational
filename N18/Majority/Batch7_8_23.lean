import N18.Majority.Fees7_8

namespace N18.Majority

def steps7_8_23 := (include_str "input/steps7_8_23")

theorem passed7_8_23 :
    Packet.checkTapered (Packet.schedule taper7) law7_8 grid7 fees7_8 steps7_8_23 1506 66 = true := by
  native_decide

#print axioms passed7_8_23
end N18.Majority
