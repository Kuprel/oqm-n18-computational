import N18.Harmonic.Catalog0

namespace N18.Harmonic

def levels0_4 := (include_str "input/levels0_4.txt")

theorem upper0_4 :
    Packet.checkHigh law0_4 large0 threshold0 levels0_4 = true := by
  native_decide

#print axioms upper0_4
end N18.Harmonic
