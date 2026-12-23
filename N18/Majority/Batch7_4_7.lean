import N18.Majority.Fees7_4

namespace N18.Majority

def steps7_4_7 := (include_str "input/steps7_4_7")

theorem passed7_4_7 :
    Packet.checkTapered (Packet.schedule taper7) law7_4 grid7 fees7_4 steps7_4_7 458 66 = true := by
  native_decide

#print axioms passed7_4_7
end N18.Majority
