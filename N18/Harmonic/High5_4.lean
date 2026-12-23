import N18.Harmonic.Catalog5

namespace N18.Harmonic

def levels5_4 := (include_str "input/levels5_4.txt")

theorem upper5_4 :
    Packet.checkHigh law5_4 large5 threshold5 levels5_4 = true := by
  native_decide

#print axioms upper5_4
end N18.Harmonic
