import N18.Majority.Fees7_2

namespace N18.Majority

def steps7_2_19 := (include_str "input/steps7_2_19")

theorem passed7_2_19 :
    Packet.checkTapered (Packet.schedule taper7) law7_2 grid7 fees7_2 steps7_2_19 1244 66 = true := by
  native_decide

#print axioms passed7_2_19
end N18.Majority
