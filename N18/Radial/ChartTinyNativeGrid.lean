import N18.Radial.ChartTinyNativePlan

namespace N18.Radial.TinyNative
open N18.Radial.Fast

inductive Kind where
  | axis
  | zero
  | half
  | outer
  deriving DecidableEq

def Kind.straight : Kind → Bool
  | .axis => true
  | _ => false

def Kind.root : Kind → Rat
  | .half => 1/2
  | .outer => 37/40
  | _ => 0

def Kind.sign (k : Kind) : Rat := if k = .half then -1 else 1

structure Slopes where
  base : Table
  lat : Table
  axis : Table

structure Book where
  axis : Slopes
  zero : Slopes
  half : Slopes
  outer : Slopes

def Book.pick (P : Book) : Kind → Slopes
  | .axis => P.axis
  | .zero => P.zero
  | .half => P.half
  | .outer => P.outer

def Slopes.read (P : Slopes) (k : Kind) (Z E : Word) :=
  if k.straight then
    let X := ((E.prod Z).intersect Word.one.sym)
    let s := scan X
    ((P.base.query true s).sub (Z.prod (P.lat.query true s))).add (E.prod (P.axis.query true s))
  else
    let s := scan Z
    let v := (P.base.query true s).add ((E.prod Z).prod (P.lat.query true s))
    if k = .half then v.opp else v

def encode (x : Rat) : Word :=
  Word.pack (x.num*Word.unit/x.den) (up (x.num*Word.unit) x.den)

def bitSign (a : Bool) : Rat := if a then 1 else -1

structure Band where
  k : Kind
  b : Bool
  l : Rat
  u : Rat

namespace Band
variable (Z : Band)

def choice := if 0 ≤ bitSign Z.b * Z.k.sign * (Z.l+Z.u-2*Z.k.root) then true else false
def radius (z : Rat) := bitSign Z.b * bitSign Z.choice * Z.k.sign * (z-Z.k.root)
def apart (a : Rat) := decide (Z.u ≤ a ∨ a ≤ Z.l)
def valid (D : Key → Node) :=
  decide (Z.l < Z.u ∧ 0 ≤ Z.radius Z.l ∧ 0 ≤ Z.radius Z.u) &&
    ((List.finRange 22).all fun i =>
      let a := D i
      if (Z.k.straight,Z.b) = (a.s,a.b) then Z.apart a.l && Z.apart a.m && Z.apart a.r
      else true)

def floor (step : Rat) (P : Slopes) :=
  let E := encode (bitSign Z.choice)
  let X := (encode Z.l).hull (encode Z.u)
  let v := (encode (1+bitSign Z.choice*step)).prod (P.read Z.k X E)
  max 0 ((v.a:Rat)/Word.unit)

def create (D : Key → Node) (step : Rat) (P : Book) : Tile :=
  let m := Z.floor step (P.pick Z.k)
  ⟨Z.k.straight,Z.b,Z.l,Z.u,(basis D Z.k.straight Z.b Z.l).val,
    (basis D Z.k.straight Z.b Z.u).val,Z.radius Z.l*m,Z.radius Z.u*m⟩
end Band

def chain : Rat → List Band → Bool
  | a,[] => decide (a = 1)
  | a,Z::zs => decide (a = Z.l) && chain Z.u zs

def selected (s b : Bool) (zs : List Band) :=
  zs.filter fun Z => decide ((s,b) = (Z.k.straight,Z.b))

def complete (D : Key → Node) (zs : List Band) : Bool :=
  zs.all (fun Z => Z.valid D) &&
    ([true,false].all fun s => [true,false].all fun b => chain 0 (selected s b zs))

def certify (D : Key → Node) (zs : List Band) (P : Book) (step : Rat)
    (ps : List Entry) (t p : Vec) (n : Nat) :=
  let d := stash D
  complete d.val zs && test (stash t).val (matrix (ps.map (Entry.patch d.val))).val n (stash p).val
    (zs.map fun z => z.create d.val step P)

end N18.Radial.TinyNative
