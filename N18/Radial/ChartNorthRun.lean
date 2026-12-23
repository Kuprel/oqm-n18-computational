import N18.Radial.ChartNorthRefine
import N18.Radial.ChartFirstWalk

namespace N18.Radial.Fast.Refine
namespace Test

variable {r : Fin 13 → Nat} {c n : Nat}

/-- The rate can vary by latitude strip. A separate estimate for the
first label is allowed to pay only for that label. -/
def guarantee (H : Cache 13 Word) (x : Cell r c) (W : Spacing) : Floor :=
  if x.1.1 && x.1.2 then
    let h := H.get x.2.1.1
    save2 fun s => max 0 (h.prod (W.ends.get s).z).a
  else ⟨0,0⟩

def stepFloor (Z : Test r c) (H : Cache 13 Word) (V : Sheet (n+1))
    (B : Book (n+1)) (x : Cell r c) :=
  let W := Z.spacing x
  Quad.cover V Z.depth W (guarantee H x W) (Z.quad x) B

def collectFloor (Z : Test r c) (H : Cache 13 Word) (V : Sheet (n+1)) :=
  walk (Z.stepFloor H V) (Book.empty (n+1))

end Test
end N18.Radial.Fast.Refine
