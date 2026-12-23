import N18.Harmonic.Checklist
import N18.Harmonic.Angles2
import N18.Harmonic.Map2
import N18.Harmonic.Equator2

/-! # Bias 150000/1000000 through 160000/1000000 -/
namespace N18.Harmonic

def batch2 (z0 z1 z2 z3 z4 z5 : String) : Batch :=
  ⟨true,small2,large2,curve2,threshold2,
   ⟨law2_0,witness2_0,z0⟩,
   [⟨law2_1,witness2_1,z1⟩,
    ⟨law2_2,witness2_2,z2⟩,
    ⟨law2_3,witness2_3,z3⟩,
    ⟨law2_4,witness2_4,z4⟩],
   ⟨law2_5,witness2_5,z5⟩⟩

theorem span2 (z0 z1 z2 z3 z4 z5 : String)
    (hi0 : Packet.checkHigh law2_0 large2 threshold2 z0 = true)
    (hi1 : Packet.checkHigh law2_1 large2 threshold2 z1 = true)
    (hi2 : Packet.checkHigh law2_2 large2 threshold2 z2 = true)
    (hi3 : Packet.checkHigh law2_3 large2 threshold2 z3 = true)
    (hi4 : Packet.checkHigh law2_4 large2 threshold2 z4 = true)
    (hi5 : Packet.checkHigh law2_5 large2 threshold2 z5 = true)
    (lo0 : Tiny.checkLow curve2 law2_0 small2 threshold2 witness2_0 = true)
    (lo1 : Tiny.checkLow curve2 law2_1 small2 threshold2 witness2_1 = true)
    (lo2 : Tiny.checkLow curve2 law2_2 small2 threshold2 witness2_2 = true)
    (lo3 : Tiny.checkLow curve2 law2_3 small2 threshold2 witness2_3 = true)
    (lo4 : Tiny.checkLow curve2 law2_4 small2 threshold2 witness2_4 = true)
    (lo5 : Tiny.checkLow curve2 law2_5 small2 threshold2 witness2_5 = true) :
    (batch2 z0 z1 z2 z3 z4 z5).check 150000 160000 = true := by
  have hv := verifiedMap2
  have hp := parameters2
  have hb := bounds2
  have ha := verifiedAngles2
  simp only [Bool.and_eq_true] at hv hp hb ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hc⟩,law0⟩,law1⟩,law2⟩,law3⟩,law4⟩,law5⟩,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩ := hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hδ,c0⟩,_c1⟩,_c2⟩,_c3⟩,_c4⟩,c5⟩,e0⟩,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩ := hp
  obtain ⟨⟨⟨⟨g1,g2⟩,g3⟩,g4⟩,g5⟩ := hb
  have ha₀ : angleCheck true small2.lon = true := ha.1
  have ha₁ : angleCheck true large2.lon = true := ha.2
  simp only [batch2,Batch.check,Batch.path,Batch.step,Batch.vertex,
    Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hc⟩,ha₀⟩,ha₁⟩,hδ⟩,c0⟩,c5⟩,
    ⟨⟨⟨law0,e0⟩,hi0⟩,lo0⟩⟩,
    ⟨⟨⟨b1,g1⟩,⟨⟨⟨law1,e1⟩,hi1⟩,lo1⟩⟩,
      ⟨⟨⟨b2,g2⟩,⟨⟨⟨law2,e2⟩,hi2⟩,lo2⟩⟩,
      ⟨⟨⟨b3,g3⟩,⟨⟨⟨law3,e3⟩,hi3⟩,lo3⟩⟩,
      ⟨⟨⟨b4,g4⟩,⟨⟨⟨law4,e4⟩,hi4⟩,lo4⟩⟩,
      ⟨⟨b5,g5⟩,⟨⟨⟨law5,e5⟩,hi5⟩,lo5⟩⟩⟩⟩⟩⟩⟩

#print axioms span2
end N18.Harmonic
