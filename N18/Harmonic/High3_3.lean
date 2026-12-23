import N18.Harmonic.Catalog3

namespace N18.Harmonic

def levels3_3 := (include_str "input/levels3_3.txt")

theorem upper3_3 :
    Packet.checkHigh law3_3 large3 threshold3 levels3_3 = true := by
  native_decide

#print axioms upper3_3
end N18.Harmonic
