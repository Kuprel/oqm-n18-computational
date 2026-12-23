import N18.Harmonic.Catalog5

namespace N18.Harmonic

def levels5_3 := (include_str "input/levels5_3.txt")

theorem upper5_3 :
    Packet.checkHigh law5_3 large5 threshold5 levels5_3 = true := by
  native_decide

#print axioms upper5_3
end N18.Harmonic
