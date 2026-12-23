import N18.Majority.Fees7_7

namespace N18.Majority

def steps7_7_8 := (include_str "input/steps7_7_8")

theorem passed7_7_8 :
    Packet.checkTapered (Packet.schedule taper7) law7_7 grid7 fees7_7 steps7_7_8 524 65 = true := by
  native_decide

#print axioms passed7_7_8
end N18.Majority
