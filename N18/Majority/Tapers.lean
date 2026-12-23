import N18.Majority.Packets

/-!
# A transfer parameter indexed by the tilt

The same shared pair law works for all of Alice's directions. Only her
choice of transfers can change with the tilt. No assumption on the quality
of the proposed transfers enters the proof. The acceptance test checks the
resulting rows and the protocol uses the same clipped transfers.
-/
namespace N18.Majority

abbrev Taper := Vertex → Nat → Nat

def fixedTaper : Taper := fun v _ => v.law.taper

def Vertex.atTilt (v : Vertex) (r : Taper) (k : Nat) : Vertex :=
  { v with law := { v.law with taper := r v k } }

namespace Packet

def schedule (s : String) : Taper := fun _ k => Harmonic.Packet.word s.toUTF8 k

def checkTapered (r : Taper) (v : Vertex) (g : Spec) (fees src : String)
    (off len : Nat) : Bool :=
  let b := src.toUTF8
  let c := fees.toUTF8
  ((g.tilts.drop off).take len).zipIdx.all fun x =>
    accept (v.atTilt r (off+x.2)) g x.1 (witness c b off x.2)

end Packet
end N18.Majority
