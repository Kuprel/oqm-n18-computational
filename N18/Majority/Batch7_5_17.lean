import N18.Majority.Fees7_5

namespace N18.Majority

def steps7_5_17 := (include_str "input/steps7_5_17")

theorem passed7_5_17 :
    Packet.checkTapered (Packet.schedule taper7) law7_5 grid7 fees7_5 steps7_5_17 1113 66 = true := by
  native_decide

#print axioms passed7_5_17
end N18.Majority
