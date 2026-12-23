import N18.Radial.ChartMidTrunkField

namespace N18.Radial.Fast.ShortProduct.Cascade

@[inline] def next (l h : Int64) (z : @& Word) : Word :=
  if Compact.acceptable l h && Bolt.nearby z then
    ⟨Lanes.minimum l h z.lo z.hi,-Lanes.minimum (-h) (-l) z.lo z.hi,none⟩
  else (Word.mk l h none).prod z

/-- Use the first interval product immediately as a pair of coordinates. -/
def triple (x y z : @& Word) : Word :=
  if Bolt.nearby x && Bolt.nearby y then
    next (Lanes.minimum x.lo x.hi y.lo y.hi)
      (-Lanes.minimum (-x.hi) (-x.lo) y.lo y.hi) z
  else Bolt.mul (x.prod y) z

@[inline] def merge (l h : Int64) (x y : @& Word) : Word :=
  if Bolt.nearby x && Bolt.nearby y then
    let a := Lanes.minimum x.lo x.hi y.lo y.hi
    let b := -Lanes.minimum (-x.hi) (-x.lo) y.lo y.hi
    if (Bolt.light l && Bolt.light h) && (Bolt.light a && Bolt.light b) then
      ⟨l+a,h+b,none⟩
    else (Word.mk l h none).add ⟨a,b,none⟩
  else (Word.mk l h none).sumB (x.prod y)

def pair (x y u v : @& Word) : Word :=
  if Bolt.nearby x && Bolt.nearby y then
    merge (Lanes.minimum x.lo x.hi y.lo y.hi)
      (-Lanes.minimum (-x.hi) (-x.lo) y.lo y.hi) u v
  else Fused.acc (x.prod y) u v

def chain (x y u v : @& Word) : Word :=
  if Bolt.nearby x && Bolt.nearby y then
    let l := Lanes.minimum x.lo x.hi y.lo y.hi
    let h := -Lanes.minimum (-x.hi) (-x.lo) y.lo y.hi
    if Compact.acceptable l h then
      merge (Lanes.minimum l h y.lo y.hi)
        (-Lanes.minimum (-h) (-l) y.lo y.hi) u v
    else Fused.acc ((Word.mk l h none).prod y) u v
  else Fused.acc (Bolt.mul (x.prod y) y) u v

def twice (x y : @& Word) : Word :=
  if Bolt.usable x && Bolt.usable y then
    let l := x.lo+y.lo
    let h := x.hi+y.hi
    if Bolt.light l && Bolt.light h then
      ⟨l+y.lo,h+y.hi,none⟩
    else (Word.mk l h none).add y
  else (x.sumB y).sumB y

end N18.Radial.Fast.ShortProduct.Cascade
