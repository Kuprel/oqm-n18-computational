import N18.Majority.Fees7_3

namespace N18.Majority

def steps7_3_17 := (include_str "input/steps7_3_17")

theorem passed7_3_17 :
    Packet.checkTapered (Packet.schedule taper7) law7_3 grid7 fees7_3 steps7_3_17 1113 66 = true := by
  native_decide

#print axioms passed7_3_17
end N18.Majority
