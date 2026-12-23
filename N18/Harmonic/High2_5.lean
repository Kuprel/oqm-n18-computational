import N18.Harmonic.Catalog2

namespace N18.Harmonic

def levels2_5 := (include_str "input/levels2_5.txt")

theorem upper2_5 :
    Packet.checkHigh law2_5 large2 threshold2 levels2_5 = true := by
  native_decide

#print axioms upper2_5
end N18.Harmonic
