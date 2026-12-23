import N18.Majority.Fees7_5

namespace N18.Majority

def steps7_5_9 := (include_str "input/steps7_5_9")

theorem passed7_5_9 :
    Packet.checkTapered (Packet.schedule taper7) law7_5 grid7 fees7_5 steps7_5_9 589 66 = true := by
  native_decide

#print axioms passed7_5_9
end N18.Majority
