import N18.Harmonic.Catalog5

namespace N18.Harmonic

def levels5_5 := (include_str "input/levels5_5.txt")

theorem upper5_5 :
    Packet.checkHigh law5_5 large5 threshold5 levels5_5 = true := by
  native_decide

#print axioms upper5_5
end N18.Harmonic
