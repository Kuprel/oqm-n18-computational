import N18.Harmonic.Machine

/-!
# Integer input to the majority checker

The two kinds of endpoint use a common basis of length 34. The northern
basis uses only its first 13 positions. Columns for the five partner
types have lengths 9, 5, 3, 3, 3 or 10, 6, 6, 6, 6. The four sign blocks for a given
basis position store the two independent angular coordinates.
-/
namespace N18.Majority
open Harmonic
abbrev Pos := Fin 34
abbrev Place := Pos × SignPair
abbrev Matrix := Place → Place → Nat
abbrev Word := UInt64
def weightDen : Nat := 10751
def knotN : Vector Nat 13 := #v[0,51,95,125,155,190,240,310,430,600,780,935,1000]

def reserveN (i : Place) : Nat :=
  if h : i.1.val < 13 then 80 * min 145 knotN[i.1.val] else 0

def allPlaces : List Place :=
  (List.finRange 34).flatMap fun k => allSigns.map fun s => (k,s)
def northPlaces : List Place := allPlaces.filter (fun i => i.1.val < 13)
def billed : List Place := northPlaces.filter (fun i => i.1.val != 0)
abbrev Sheet (α : Type) := Vector (α × α × α × α) 34

def fillSheet {α : Type} (f : Place → α) : Sheet α :=
  .ofFn fun j =>
    (f (j,false,false),f (j,true,false),f (j,false,true),f (j,true,true))

@[inline] def lookup {α : Type} (a : Sheet α) (i : Place) : α :=
  let v := a.get i.1
  if i.2.2 then (if i.2.1 then v.2.2.2 else v.2.2.1) else (if i.2.1 then v.2.1 else v.1)

structure Profile where
  a : Nat
  b : Nat
  d : Nat
deriving Inhabited

structure Model where
  bias : Nat
  lower : Nat
  upper : Nat
  reserve : Nat
  width : Nat
  slope : Nat
  taper : Nat
  entry : Bool → Pos → Pos → Profile

def Model.mat (f : Model) (s : Bool) (i j : Place) : Nat :=
  let u := f.entry s i.1 j.1
  2*((if i.2.1 = j.2.1 then u.a else u.b) + (if i.2.2 = j.2.2 then 0 else u.d))

structure Hat where
  j : Fin 33
  l : Nat
  r : Nat
  w : Nat
deriving Inhabited
def Hat.span (p : Hat) := p.l + p.r

structure Band where
  z : Nat
  lo : Nat
  hi : Nat
deriving Inhabited

structure North where
  b : Band
  h : Hat
deriving Inhabited

structure Triple where
  id : Nat
  x : Nat
  low : Band
  high : Band
  roll : Nat
  h₁ : Hat
  h₂ : Hat
  h₃ : Hat
  h₄ : Hat
  h₅ : Hat
deriving Inhabited

structure Caps where
  left : Nat
  right : Nat
  height : Nat
deriving Inhabited

structure Spec where
  delta : Nat
  eps : Nat
  ns : List North
  ts : List Triple
  north : List Ray
  south : List Ray
  tilts : List Tilt

structure Vertex where
  law : Model
  tops : Triple → Caps

structure Coeff where
  a : Int
  b : Int
  c : Int
deriving Inhabited

def Coeff.corner (p : Coeff) (i : SignPair) :=
  p.a + (if i.1 then -p.b else p.b) + (if i.2 then -p.c else p.c)

abbrev Quote := Pos → Coeff
abbrev Volume (n : Nat) := Vector (Fast.Line n) 34

structure Witness where
  tag : Quote
  tie : Nat
  incl : Nat
  steps : Nat
  data : Volume (steps+1)

/-- The only angular data needed by the grid sums are the two cosines.
The price test uses the integer coordinates. The levels use lower
bounds on all four angular weights, with an error budget of one tick. -/
structure Node where
  ray : Ray
  pt : Fast.Point
deriving Inhabited

def mkNode (r : Ray) : Node :=
  ⟨r,{ Fast.point r with f := Fast.four fun i =>
   ((Fast.coord r.x i.1 - 1)*(Fast.coord r.y i.2 - 1)*H/(4*U*U)).toUInt64 }⟩

structure Item where
  node : Node
  cost : Nat
deriving Inhabited

structure Row where
  hat : Hat
  items : List Item
deriving Inhabited

end N18.Majority
