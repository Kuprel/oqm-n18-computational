import N18.Harmonic.Checklist
import N18.Harmonic.Angles0
import N18.Harmonic.Map0
import N18.Harmonic.Equator0

/-! # Bias 140000/1000000 through 145000/1000000 -/
namespace N18.Harmonic

def batch0 (z0 z1 z2 z3 z4 z5 : String) : Batch :=
  ⟨true,small0,large0,curve0,threshold0,
   ⟨law0_0,witness0_0,z0⟩,
   [⟨law0_1,witness0_1,z1⟩,
    ⟨law0_2,witness0_2,z2⟩,
    ⟨law0_3,witness0_3,z3⟩,
    ⟨law0_4,witness0_4,z4⟩],
   ⟨law0_5,witness0_5,z5⟩⟩

theorem span0 (z0 z1 z2 z3 z4 z5 : String)
    (hi0 : Packet.checkHigh law0_0 large0 threshold0 z0 = true)
    (hi1 : Packet.checkHigh law0_1 large0 threshold0 z1 = true)
    (hi2 : Packet.checkHigh law0_2 large0 threshold0 z2 = true)
    (hi3 : Packet.checkHigh law0_3 large0 threshold0 z3 = true)
    (hi4 : Packet.checkHigh law0_4 large0 threshold0 z4 = true)
    (hi5 : Packet.checkHigh law0_5 large0 threshold0 z5 = true)
    (lo0 : Tiny.checkLow curve0 law0_0 small0 threshold0 witness0_0 = true)
    (lo1 : Tiny.checkLow curve0 law0_1 small0 threshold0 witness0_1 = true)
    (lo2 : Tiny.checkLow curve0 law0_2 small0 threshold0 witness0_2 = true)
    (lo3 : Tiny.checkLow curve0 law0_3 small0 threshold0 witness0_3 = true)
    (lo4 : Tiny.checkLow curve0 law0_4 small0 threshold0 witness0_4 = true)
    (lo5 : Tiny.checkLow curve0 law0_5 small0 threshold0 witness0_5 = true) :
    (batch0 z0 z1 z2 z3 z4 z5).check 140000 145000 = true := by
  have hv := verifiedMap0
  have hp := parameters0
  have hb := bounds0
  have ha := verifiedAngles0
  simp only [Bool.and_eq_true] at hv hp hb ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hc⟩,law0⟩,law1⟩,law2⟩,law3⟩,law4⟩,law5⟩,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩ := hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hδ,c0⟩,_c1⟩,_c2⟩,_c3⟩,_c4⟩,c5⟩,e0⟩,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩ := hp
  obtain ⟨⟨⟨⟨g1,g2⟩,g3⟩,g4⟩,g5⟩ := hb
  have ha₀ : angleCheck true small0.lon = true := ha.1
  have ha₁ : angleCheck true large0.lon = true := ha.2
  simp only [batch0,Batch.check,Batch.path,Batch.step,Batch.vertex,
    Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hc⟩,ha₀⟩,ha₁⟩,hδ⟩,c0⟩,c5⟩,
    ⟨⟨⟨law0,e0⟩,hi0⟩,lo0⟩⟩,
    ⟨⟨⟨b1,g1⟩,⟨⟨⟨law1,e1⟩,hi1⟩,lo1⟩⟩,
      ⟨⟨⟨b2,g2⟩,⟨⟨⟨law2,e2⟩,hi2⟩,lo2⟩⟩,
      ⟨⟨⟨b3,g3⟩,⟨⟨⟨law3,e3⟩,hi3⟩,lo3⟩⟩,
      ⟨⟨⟨b4,g4⟩,⟨⟨⟨law4,e4⟩,hi4⟩,lo4⟩⟩,
      ⟨⟨b5,g5⟩,⟨⟨⟨law5,e5⟩,hi5⟩,lo5⟩⟩⟩⟩⟩⟩⟩

#print axioms span0
end N18.Harmonic
