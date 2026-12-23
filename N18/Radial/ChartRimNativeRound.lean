import N18.Radial.ChartRimNativeBoard

namespace N18.Radial.TinyNative.Rim
def raised (u : Rat) : Rat := ((scale u * 100000000).ceil:Rat) / 100000000

namespace Slice
variable (J : Slice) (B : Arc)

def fastItem (D : Key → Node) (G : Guide) (P Q : Slopes) : Tile :=
  let w := raised (J.high B)
  let v := stash fun i => w * crest D B.k.straight B.b (J.low B) (J.high B) i
  let a := w * J.floorRate B G (J.amount B G P Q)
  ⟨B.k.straight,B.b,J.l,J.u,v.val,v.val,a*J.l,a*J.u⟩
end Slice

def fastBuild (D : Key → Node) (G : Guide) (P Q : Book) (bs : List Arc) :=
  bs.map fun B =>
    let p := P.pick B.k
    let q := Q.pick B.k
    B.cells.map fun J => J.fastItem B D G p q

def fastCheck (D : Key → Node) (base top : List Entry) (l u : Rat)
    (G : Guide) (P Q : Book) (bs : List Arc) (t p : Vec) (n : Nat) :=
  let d := stash D
  let U := Cap.board d.val base top l u
  allowed d.val U.read &&
    Cap.finish U.read (stash p).val (Cap.peel (stash t).val U.read n (fastBuild d.val G P Q bs))

end N18.Radial.TinyNative.Rim
