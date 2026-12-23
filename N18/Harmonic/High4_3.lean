import N18.Harmonic.Catalog4

namespace N18.Harmonic

def levels4_3 := (include_str "input/levels4_3.txt")

theorem upper4_3 :
    Packet.checkHigh law4_3 large4 threshold4 levels4_3 = true := by
  native_decide

#print axioms upper4_3
end N18.Harmonic
