import N18.Harmonic.Checklist
import N18.Harmonic.Angles3
import N18.Harmonic.Map3
import N18.Harmonic.Equator3

/-! # Bias 160000/1000000 through 165000/1000000 -/
namespace N18.Harmonic

def batch3 (z0 z1 z2 z3 z4 : String) : Batch :=
  ⟨false,small3,large3,curve3,threshold3,
   ⟨law3_0,witness3_0,z0⟩,
   [⟨law3_1,witness3_1,z1⟩,
    ⟨law3_2,witness3_2,z2⟩,
    ⟨law3_3,witness3_3,z3⟩],
   ⟨law3_4,witness3_4,z4⟩⟩

theorem span3 (z0 z1 z2 z3 z4 : String)
    (hi0 : Packet.checkHigh law3_0 large3 threshold3 z0 = true)
    (hi1 : Packet.checkHigh law3_1 large3 threshold3 z1 = true)
    (hi2 : Packet.checkHigh law3_2 large3 threshold3 z2 = true)
    (hi3 : Packet.checkHigh law3_3 large3 threshold3 z3 = true)
    (hi4 : Packet.checkHigh law3_4 large3 threshold3 z4 = true)
    (lo0 : Tiny.checkLow curve3 law3_0 small3 threshold3 witness3_0 = true)
    (lo1 : Tiny.checkLow curve3 law3_1 small3 threshold3 witness3_1 = true)
    (lo2 : Tiny.checkLow curve3 law3_2 small3 threshold3 witness3_2 = true)
    (lo3 : Tiny.checkLow curve3 law3_3 small3 threshold3 witness3_3 = true)
    (lo4 : Tiny.checkLow curve3 law3_4 small3 threshold3 witness3_4 = true) :
    (batch3 z0 z1 z2 z3 z4).check 160000 165000 = true := by
  have hv := verifiedMap3
  have hp := parameters3
  have hb := bounds3
  have ha := verifiedAngles3
  simp only [Bool.and_eq_true] at hv hp hb ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hc⟩,law0⟩,law1⟩,law2⟩,law3⟩,law4⟩,b1⟩,b2⟩,b3⟩,b4⟩ := hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hδ,c0⟩,_c1⟩,_c2⟩,_c3⟩,c4⟩,e0⟩,e1⟩,e2⟩,e3⟩,e4⟩ := hp
  obtain ⟨⟨⟨g1,g2⟩,g3⟩,g4⟩ := hb
  have ha₀ : angleCheck false small3.lon = true := ha.1
  have ha₁ : angleCheck false large3.lon = true := ha.2
  simp only [batch3,Batch.check,Batch.path,Batch.step,Batch.vertex,
    Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hc⟩,ha₀⟩,ha₁⟩,hδ⟩,c0⟩,c4⟩,
    ⟨⟨⟨law0,e0⟩,hi0⟩,lo0⟩⟩,
    ⟨⟨⟨b1,g1⟩,⟨⟨⟨law1,e1⟩,hi1⟩,lo1⟩⟩,
      ⟨⟨⟨b2,g2⟩,⟨⟨⟨law2,e2⟩,hi2⟩,lo2⟩⟩,
      ⟨⟨⟨b3,g3⟩,⟨⟨⟨law3,e3⟩,hi3⟩,lo3⟩⟩,
      ⟨⟨b4,g4⟩,⟨⟨⟨law4,e4⟩,hi4⟩,lo4⟩⟩⟩⟩⟩⟩

#print axioms span3
end N18.Harmonic
