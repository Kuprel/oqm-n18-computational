import N18.Harmonic.Catalog5

namespace N18.Harmonic

def levels5_0 := (include_str "input/levels5_0.txt")

theorem upper5_0 :
    Packet.checkHigh law5_0 large5 threshold5 levels5_0 = true := by
  native_decide

#print axioms upper5_0
end N18.Harmonic
