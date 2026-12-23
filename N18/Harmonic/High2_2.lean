import N18.Harmonic.Catalog2

namespace N18.Harmonic

def levels2_2 := (include_str "input/levels2_2.txt")

theorem upper2_2 :
    Packet.checkHigh law2_2 large2 threshold2 levels2_2 = true := by
  native_decide

#print axioms upper2_2
end N18.Harmonic
