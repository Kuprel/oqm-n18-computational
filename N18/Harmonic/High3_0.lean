import N18.Harmonic.Catalog3

namespace N18.Harmonic

def levels3_0 := (include_str "input/levels3_0.txt")

theorem upper3_0 :
    Packet.checkHigh law3_0 large3 threshold3 levels3_0 = true := by
  native_decide

#print axioms upper3_0
end N18.Harmonic
