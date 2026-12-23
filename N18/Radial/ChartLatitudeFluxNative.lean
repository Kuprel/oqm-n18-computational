import N18.Radial.ChartTinyFocusCapture

namespace N18.Radial.TinyNative.Delta.Stream
open N18.Radial.Fast

/-- The interval for the horizontal axis coordinate can be shared by
many changes of bias and tilt. -/
structure Slice where
  h : Word
  w : Word
  δ : Rat
  n : Nat

structure Face where
  k : Kind
  g : Bool
  j : Bool
  pos : Bool

def faces := [Kind.axis,.zero,.half,.outer].flatMap fun k =>
  [true,false].flatMap fun g =>
  let d := if k = .half then !g else g
  if (k.straight,g) = (true,true) then [] else [Face.mk k g true d,Face.mk k g false (!d)]

def Face.band (z : Face) (s : Slice) (i : Nat) : BandData := ⟨z.k,z.g,z.pos,arc s.n i⟩

def Face.proj (z : Face) (s : Slice) (i : Nat) := (z.band s i).shift 0 (2*s.δ)

def Face.position (z : Face) (s : Slice) (i : Nat) :=
  Shifted.capture s.h s.w Word.one (z.proj s i) (z.band s i).a.lon (some z.j)

def Face.speed (z : Face) (s : Slice) (i : Nat) :=
  let p := z.position s i
  if z.k.root = 0 ∧ z.pos = false then 0
  else if (p.raw.flip z.j).b < 0 then 0
  else s.δ + max 0 (rat (p.side.flip (!z.pos)).b)

def Face.pane (z : Face) (D : Key → Node) (s : Slice) (i : Nat) :=
  Shifted.rectangle D z.k.straight z.g (z.position s i)

def Face.fee (z : Face) (D : Key → Node) (s : Slice) (i : Nat) (v : Axis → Rat) :=
  let k := z.speed s i
  if k = 0 then 0 else (k / 2^s.n) * max 0 (Shifted.bill v (z.pane D s i))

def value (D : Key → Node) (s : Slice) (v : Axis → Rat) :=
  (faces.map fun z => ((List.range (2^s.n)).map fun i => z.fee D s i v).sum).sum

end N18.Radial.TinyNative.Delta.Stream
