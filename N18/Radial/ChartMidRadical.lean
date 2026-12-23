import N18.Radial.ChartMidCasting

namespace N18.Radial.Fast.ShortProduct.Radical

/-- Rounded square in the same fixed-point units as the radicand. -/
@[inline] def square (k : Nat) : Int :=
  let w := k.toUInt64
  (quotient w w + (w*w % 2199023255552 + 2199023255551) / 2199023255552).toNat

/-- The approximate root is accepted only after two exact comparisons. -/
def checked (x : Int) :=
  let k := (x.toNat.toUInt64.toFloat * (2199023255552:UInt64).toFloat).sqrt.toUInt64.toNat
  if 0 ≤ x ∧ k < 140737488355327 ∧ square k ≤ x ∧ x < square (k+1) then
    Int.ofNat k
  else ShortProduct.root x

def normal (a : Word) :=
  let v := Word.one.subB (Bolt.mul a a)
  (Word.pack (checked (max 0 v.a)) (checked v.b + 1)).clamp

@[inline] def symmetric (x : Word) :=
  if x.raw.isNone && Bolt.light x.hi then Word.mk (-x.hi) x.hi none else x.sym

def closer (x y : Word) := x.intersect (symmetric y)
def near (x r : Word) := (x.add (symmetric r)).intersect Word.one.sym

@[inline] def cost (s : Bool) (d : Four Word) : Nat :=
  let a := (Charges.upper s d.f.f).toNat
  let b := (Charges.upper s d.f.t).toNat
  let c := (Charges.upper s d.t.f).toNat
  let e := (Charges.upper s d.t.t).toNat
  (a+b+c+e+7)/8

def net (s : Bool) (v : Shortcuts.Tile) :=
  Charges.lower s v.point - Int.ofNat (cost s v.diag)

def pair (x y : Shortcuts.Tile) : Two (Two Int) :=
  ⟨⟨net true x,net true y⟩,⟨net false x,net false y⟩⟩

end N18.Radial.Fast.ShortProduct.Radical
