import N18.Radial.ChartMidSqrt

namespace N18.Radial.Fast.ShortProduct.Diagonal

@[inline] def pos (x : Int64) :=
  if (0:UInt64).toInt64 ≤ x then x.toUInt64 else (0:UInt64)

@[inline] def part (s : Bool) (x : @& Word) := pos (if s then x.hi else -x.lo)

@[inline] def narrow (d : @& Four Word) :=
  (Bolt.nearby d.f.f && Bolt.nearby d.f.t) && (Bolt.nearby d.t.f && Bolt.nearby d.t.t)

@[inline] def cost (s : Bool) (d : @& Four Word) :=
  (part s d.f.f + part s d.f.t + part s d.t.f + part s d.t.t + 7)/8

@[inline] def both (v : @& Shortcuts.Tile) : Two Int :=
  if narrow v.diag then
    ⟨v.point.a - Int.ofNat (cost true v.diag).toNat,
      -v.point.b - Int.ofNat (cost false v.diag).toNat⟩
  else ⟨Radical.net true v,Radical.net false v⟩

def pair (x y : @& Shortcuts.Tile) : Two (Two Int) :=
  let u := both x
  let v := both y
  ⟨⟨u.t,v.t⟩,⟨u.f,v.f⟩⟩

end N18.Radial.Fast.ShortProduct.Diagonal
