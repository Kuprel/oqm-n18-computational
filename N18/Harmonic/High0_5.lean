import N18.Harmonic.Catalog0

namespace N18.Harmonic

def levels0_5 := (include_str "input/levels0_5.txt")

theorem upper0_5 :
    Packet.checkHigh law0_5 large0 threshold0 levels0_5 = true := by
  native_decide

#print axioms upper0_5
end N18.Harmonic
