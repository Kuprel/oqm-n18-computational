import N18.Harmonic.Catalog5

namespace N18.Harmonic

def levels5_1 := (include_str "input/levels5_1.txt")

theorem upper5_1 :
    Packet.checkHigh law5_1 large5 threshold5 levels5_1 = true := by
  native_decide

#print axioms upper5_1
end N18.Harmonic
