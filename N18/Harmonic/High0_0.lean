import N18.Harmonic.Catalog0

namespace N18.Harmonic

def levels0_0 := (include_str "input/levels0_0.txt")

theorem upper0_0 :
    Packet.checkHigh law0_0 large0 threshold0 levels0_0 = true := by
  native_decide

#print axioms upper0_0
end N18.Harmonic
