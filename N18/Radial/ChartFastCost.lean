import N18.Radial.ChartFastGeometry

namespace N18.Radial.Fast


@[inline] def sum4 (f : Pair → Int) :=
  f (false,false) + f (false,true) + f (true,false) + f (true,true)

def up (x d : Int) := -((-x)/d)

namespace Enclosure

def zero : Enclosure := ⟨Word.zero,fun _ => Word.zero,fun _ _ => Word.zero⟩

def add (E T : Enclosure) : Enclosure where
  v := E.v.add T.v
  g i := (E.g i).add (T.g i)
  h i j := (E.h i j).add (T.h i j)

def signed (E : Enclosure) (b : Bool) : Enclosure :=
  if b then E else ⟨E.v.opp,fun i => (E.g i).opp,fun i j => (E.h i j).opp⟩

def sub (E T : Enclosure) := E.add (T.signed false)

def hull (E T : Enclosure) : Enclosure where
  v := E.v.hull T.v
  g i := (E.g i).hull (T.g i)
  h i j := (E.h i j).hull (T.h i j)

def positive (E : Enclosure) :=
  if E.v.b < 0 then zero else if E.v.a < 0 then E.hull zero else E

def demand (A : Bool → Enclosure) := (A true).positive.add (A false).positive

def bound (X : Word) := max 0 (max (-X.a) X.b)

def upper (E : Enclosure) (i j : Pair) :=
  if i=j then max 0 (-(E.h i i).a) else bound (E.h i j)

def bill (A : Bool → Word) := max 0 (A true).b + max 0 (A false).b

def limit (E : Enclosure) := sum4 fun i => bound (E.g i)
def fine (E : Enclosure) := up (sum4 fun i => E.upper i i) 8
def coarse (E : Enclosure) := up (sum4 fun i => sum4 (E.upper i)) 2

def bottom (E : Enclosure) (d δ : Int) :=
  let e := E.fine
  max δ (d - if δ + e ≤ d-E.limit then e else E.coarse)

end Enclosure

structure Rates where
  first : Word
  slope : Word
  delta : Word
  change : Word
  gap : Word
  start : Word

namespace Anchor
def dz (A : Anchor) (W : Sizes) (i : Pair) := A.l.prod (W.da i)

def ddz (A : Anchor) (W : Sizes) (i j : Pair) := A.z.opp.prod ((W.da i).prod (W.da j))
end Anchor

namespace Rates
variable (R : Rates) (A : Anchor) (W : Sizes)

def dz := (R.delta.add (R.change.prod A.c)).prod R.gap

def mix := R.change.prod R.gap

def dc := R.slope.add (R.mix.prod (A.z.sub R.start))

def val := (R.first.add (R.slope.prod A.c)).add ((R.dz A).prod (A.z.sub R.start))

def atAnchor : Enclosure :=
  let x := R.dz A
  let t := R.dc A
  let u := R.mix
  let d := A.dz W
  let c := W.dc
  ⟨R.val A,
    fun i => (x.prod (d i)).add (t.prod (c i)),
    fun i j => (x.prod (A.ddz W i j)).add
      (u.prod (((d i).prod (c j)).add ((d j).prod (c i))))⟩

def bound := R.atAnchor (A.wide W) W

end Rates
end N18.Radial.Fast
