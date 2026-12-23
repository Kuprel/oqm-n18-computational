import N18.Harmonic.Catalog4

namespace N18.Harmonic

def levels4_4 := (include_str "input/levels4_4.txt")

theorem upper4_4 :
    Packet.checkHigh law4_4 large4 threshold4 levels4_4 = true := by
  native_decide

#print axioms upper4_4
end N18.Harmonic
