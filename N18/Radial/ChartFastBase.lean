import Init

namespace N18.Radial.Fast

@[inline] def high (x : UInt64) := x / 4294967296
@[inline] def low (x : UInt64) := x % 4294967296
@[inline] def leading (x y : UInt64) := high x * high y
@[inline] def trailing (x y : UInt64) := low x * low y
@[inline] def middle (x y : UInt64) :=
  high (trailing x y) + high x * low y + high y * low x
@[inline] def quotient (x y : UInt64) :=
  leading x y * 8388608 + middle x y / 512
@[inline] def exactBit (x y : UInt64) :=
  middle x y % 512 == 0 && low (trailing x y) == 0

@[inline] def absWord (x : Int64) := (if x < 0 then -x else x).toUInt64
@[inline] def failed : Int64 := 9223372036854775807

@[inline] def rounded (a b : UInt64) (negative : Bool) : Int64 :=
  let v := quotient a b
  if leading a b ≥ 549755813888 then failed
  else if negative then
    -(if exactBit a b then v else v+1).toInt64
  else v.toInt64

@[inline] def lower (x y : Int64) :=
  rounded (absWord x) (absWord y) (decide (x < 0) != decide (y < 0))

structure Raw where
  lo : Int
  hi : Int

structure Word where
  lo : Int64
  hi : Int64
  raw : Option Raw

namespace Word

@[inline] def read (w : Word) : Raw :=
  match w.raw with
  | some x => x
  | none => ⟨w.lo.toInt, w.hi.toInt⟩

@[inline] def fits (x : Int) : Bool :=
  decide (-9223372036854775808 ≤ x) && decide (x < 9223372036854775808)

@[inline] def pack (x y : Int) : Word :=
  if fits x && fits y then ⟨Int64.ofInt x, Int64.ofInt y, none⟩
  else ⟨0,0,some ⟨x,y⟩⟩

@[inline] def light (x : Int64) : Bool :=
  decide (-4611686018427387904 < x) && decide (x < 4611686018427387904)

@[inline] def usable (x : Word) : Bool := x.raw.isNone && light x.lo && light x.hi

@[noinline] def fallback (x y : Word) : Word :=
  let a := x.read.lo * y.read.lo
  let b := x.read.lo * y.read.hi
  let c := x.read.hi * y.read.lo
  let d := x.read.hi * y.read.hi
  pack (min (min a b) (min c d) / 2199023255552) (-((-max (max a b) (max c d)) / 2199023255552))

@[inline] def least (a b c d : Int64) := min (min (lower a c) (lower a d)) (min (lower b c) (lower b d))

@[inline] def small (a b c d : Int64) :=
  lower a c != failed && lower a d != failed && lower b c != failed && lower b d != failed

def mul (x y : Word) : Word :=
  if x.usable && y.usable && small x.lo x.hi y.lo y.hi then
    ⟨least x.lo x.hi y.lo y.hi,-least (-x.lo) (-x.hi) y.lo y.hi,none⟩
  else fallback x y

def add (x y : Word) : Word :=
  if x.usable && y.usable then ⟨x.lo+y.lo,x.hi+y.hi,none⟩
  else pack (x.read.lo + y.read.lo) (x.read.hi + y.read.hi)

def opp (x : Word) : Word :=
  if x.usable then ⟨-x.hi,-x.lo,none⟩
  else pack (-x.read.hi) (-x.read.lo)

end Word
end N18.Radial.Fast
