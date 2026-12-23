import N18.Majority.Fees7_5

namespace N18.Majority

def steps7_5_21 := (include_str "input/steps7_5_21")

theorem passed7_5_21 :
    Packet.checkTapered (Packet.schedule taper7) law7_5 grid7 fees7_5 steps7_5_21 1375 66 = true := by
  native_decide

#print axioms passed7_5_21
end N18.Majority
