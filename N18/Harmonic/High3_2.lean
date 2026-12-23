import N18.Harmonic.Catalog3

namespace N18.Harmonic

def levels3_2 := (include_str "input/levels3_2.txt")

theorem upper3_2 :
    Packet.checkHigh law3_2 large3 threshold3 levels3_2 = true := by
  native_decide

#print axioms upper3_2
end N18.Harmonic
