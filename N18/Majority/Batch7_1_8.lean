import N18.Majority.Fees7_1

namespace N18.Majority

def steps7_1_8 := (include_str "input/steps7_1_8")

theorem passed7_1_8 :
    Packet.checkTapered (Packet.schedule taper7) law7_1 grid7 fees7_1 steps7_1_8 524 65 = true := by
  native_decide

#print axioms passed7_1_8
end N18.Majority
