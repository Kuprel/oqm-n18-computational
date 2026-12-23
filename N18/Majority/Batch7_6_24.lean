import N18.Majority.Fees7_6

namespace N18.Majority

def steps7_6_24 := (include_str "input/steps7_6_24")

theorem passed7_6_24 :
    Packet.checkTapered (Packet.schedule taper7) law7_6 grid7 fees7_6 steps7_6_24 1572 65 = true := by
  native_decide

#print axioms passed7_6_24
end N18.Majority
