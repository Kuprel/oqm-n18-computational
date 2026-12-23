import N18.Majority.Fees7_8

namespace N18.Majority

def steps7_8_24 := (include_str "input/steps7_8_24")

theorem passed7_8_24 :
    Packet.checkTapered (Packet.schedule taper7) law7_8 grid7 fees7_8 steps7_8_24 1572 65 = true := by
  native_decide

#print axioms passed7_8_24
end N18.Majority
