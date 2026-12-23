import N18.Harmonic.Catalog2

namespace N18.Harmonic

def levels2_3 := (include_str "input/levels2_3.txt")

theorem upper2_3 :
    Packet.checkHigh law2_3 large2 threshold2 levels2_3 = true := by
  native_decide

#print axioms upper2_3
end N18.Harmonic
