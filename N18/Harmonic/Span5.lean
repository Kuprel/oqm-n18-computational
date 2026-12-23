import N18.Harmonic.Checklist
import N18.Harmonic.Angles5
import N18.Harmonic.Map5
import N18.Harmonic.Equator5

/-! # Bias 170000/1000000 through 180000/1000000 -/
namespace N18.Harmonic

def batch5 (z0 z1 z2 z3 z4 z5 : String) : Batch :=
  ⟨false,small5,large5,curve5,threshold5,
   ⟨law5_0,witness5_0,z0⟩,
   [⟨law5_1,witness5_1,z1⟩,
    ⟨law5_2,witness5_2,z2⟩,
    ⟨law5_3,witness5_3,z3⟩,
    ⟨law5_4,witness5_4,z4⟩],
   ⟨law5_5,witness5_5,z5⟩⟩

theorem span5 (z0 z1 z2 z3 z4 z5 : String)
    (hi0 : Packet.checkHigh law5_0 large5 threshold5 z0 = true)
    (hi1 : Packet.checkHigh law5_1 large5 threshold5 z1 = true)
    (hi2 : Packet.checkHigh law5_2 large5 threshold5 z2 = true)
    (hi3 : Packet.checkHigh law5_3 large5 threshold5 z3 = true)
    (hi4 : Packet.checkHigh law5_4 large5 threshold5 z4 = true)
    (hi5 : Packet.checkHigh law5_5 large5 threshold5 z5 = true)
    (lo0 : Tiny.checkLow curve5 law5_0 small5 threshold5 witness5_0 = true)
    (lo1 : Tiny.checkLow curve5 law5_1 small5 threshold5 witness5_1 = true)
    (lo2 : Tiny.checkLow curve5 law5_2 small5 threshold5 witness5_2 = true)
    (lo3 : Tiny.checkLow curve5 law5_3 small5 threshold5 witness5_3 = true)
    (lo4 : Tiny.checkLow curve5 law5_4 small5 threshold5 witness5_4 = true)
    (lo5 : Tiny.checkLow curve5 law5_5 small5 threshold5 witness5_5 = true) :
    (batch5 z0 z1 z2 z3 z4 z5).check 170000 180000 = true := by
  have hv := verifiedMap5
  have hp := parameters5
  have hb := bounds5
  have ha := verifiedAngles5
  simp only [Bool.and_eq_true] at hv hp hb ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hc⟩,law0⟩,law1⟩,law2⟩,law3⟩,law4⟩,law5⟩,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩ := hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hδ,c0⟩,_c1⟩,_c2⟩,_c3⟩,_c4⟩,c5⟩,e0⟩,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩ := hp
  obtain ⟨⟨⟨⟨g1,g2⟩,g3⟩,g4⟩,g5⟩ := hb
  have ha₀ : angleCheck false small5.lon = true := ha.1
  have ha₁ : angleCheck false large5.lon = true := ha.2
  simp only [batch5,Batch.check,Batch.path,Batch.step,Batch.vertex,
    Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hc⟩,ha₀⟩,ha₁⟩,hδ⟩,c0⟩,c5⟩,
    ⟨⟨⟨law0,e0⟩,hi0⟩,lo0⟩⟩,
    ⟨⟨⟨b1,g1⟩,⟨⟨⟨law1,e1⟩,hi1⟩,lo1⟩⟩,
      ⟨⟨⟨b2,g2⟩,⟨⟨⟨law2,e2⟩,hi2⟩,lo2⟩⟩,
      ⟨⟨⟨b3,g3⟩,⟨⟨⟨law3,e3⟩,hi3⟩,lo3⟩⟩,
      ⟨⟨⟨b4,g4⟩,⟨⟨⟨law4,e4⟩,hi4⟩,lo4⟩⟩,
      ⟨⟨b5,g5⟩,⟨⟨⟨law5,e5⟩,hi5⟩,lo5⟩⟩⟩⟩⟩⟩⟩

#print axioms span5
end N18.Harmonic
