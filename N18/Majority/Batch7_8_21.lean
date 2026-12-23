import N18.Majority.Fees7_8

namespace N18.Majority

def steps7_8_21 := (include_str "input/steps7_8_21")

theorem passed7_8_21 :
    Packet.checkTapered (Packet.schedule taper7) law7_8 grid7 fees7_8 steps7_8_21 1375 66 = true := by
  native_decide

#print axioms passed7_8_21
end N18.Majority
