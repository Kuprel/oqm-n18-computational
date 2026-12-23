import N18.Majority.Fees7_5

namespace N18.Majority

def steps7_5_10 := (include_str "input/steps7_5_10")

theorem passed7_5_10 :
    Packet.checkTapered (Packet.schedule taper7) law7_5 grid7 fees7_5 steps7_5_10 655 65 = true := by
  native_decide

#print axioms passed7_5_10
end N18.Majority
