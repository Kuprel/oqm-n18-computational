import N18.Majority.Fees7_2

namespace N18.Majority

def steps7_2_16 := (include_str "input/steps7_2_16")

theorem passed7_2_16 :
    Packet.checkTapered (Packet.schedule taper7) law7_2 grid7 fees7_2 steps7_2_16 1048 65 = true := by
  native_decide

#print axioms passed7_2_16
end N18.Majority
