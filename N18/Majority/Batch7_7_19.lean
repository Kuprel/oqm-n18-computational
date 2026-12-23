import N18.Majority.Fees7_7

namespace N18.Majority

def steps7_7_19 := (include_str "input/steps7_7_19")

theorem passed7_7_19 :
    Packet.checkTapered (Packet.schedule taper7) law7_7 grid7 fees7_7 steps7_7_19 1244 66 = true := by
  native_decide

#print axioms passed7_7_19
end N18.Majority
