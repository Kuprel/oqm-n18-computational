import N18.Radial.ChartMidJetIndex
import N18.Radial.ChartMidJetRamp

namespace N18.Radial.Fast.ShortProduct.Banks

open Edges DirectPath

structure Segment where
  valid : Bool
  ls : Array Word
  rs : Array Word

def segment (neg : Bool) (j : Nat) (t : Table) (i : PairIndex) : Segment :=
  let x := if neg then t.neg else t.pos
  let a := if neg then i.neg else i.pos
  match a.bind (junction 11 j x) with
  | some (.node ls rs _ _) => ⟨true,ls,rs⟩
  | _ => ⟨false,#[],#[]⟩

structure Octet (α : Type) where
  v₀ : α
  v₁ : α
  x₀ : α
  x₁ : α
  xx₀ : α
  xx₁ : α
  c : α
  cx : α

def group (neg : Bool) (j : Nat) (t : Library) (s : Shelf) : Octet Segment :=
  ⟨segment neg j t.val.base s.v₀,
    segment neg j t.val.dest s.v₁,
    segment neg j t.dx.base s.x₀,
    segment neg j t.dx.dest s.x₁,
    segment neg j t.dxx.base s.xx₀,
    segment neg j t.dxx.dest s.xx₁,
    segment neg j t.dc s.c,
    segment neg j t.dcx s.cx⟩

def valid (g : Octet Segment) :=
  g.v₀.valid && g.v₁.valid && g.x₀.valid && g.x₁.valid && g.xx₀.valid && g.xx₁.valid && g.c.valid && g.cx.valid

@[inline] def member (l : Bool) (i : Nat) (s : Segment) :=
  let a := if l then s.ls else s.rs
  a[i]?.getD Word.zero

def gather (g : Octet Segment) (l : Bool) (i : Nat) : Octet Word :=
  ⟨member l i g.v₀,
    member l i g.v₁,
    member l i g.x₀,
    member l i g.x₁,
    member l i g.xx₀,
    member l i g.xx₁,
    member l i g.c,
    member l i g.cx⟩

abbrev Deck := Triple (Octet Word)

def sheets (neg : Bool) (j : Nat) (t : Triple Library) (s : Triple Shelf) :=
  Triple.mk (group neg j t.base s.base) (group neg j t.lat s.lat) (group neg j t.axis s.axis)

def groupAt (u : Triple (Octet Segment)) (l : Bool) (i : Nat) : Deck :=
  ⟨gather u.base l i,gather u.lat l i,gather u.axis l i⟩

structure Slot where
  n : Nat
  l : Cache n Deck
  r : Cache n Deck

def pack (u : Triple (Octet Segment)) : Slot :=
  let n := if valid u.base && valid u.lat && valid u.axis then u.base.v₀.ls.size else 0
  ⟨n,cache fun i => groupAt u true i.val,cache fun i => groupAt u false i.val⟩

abbrev Catalog := Cache 2048 Slot

def catalog (neg : Bool) (t : Triple Library) (s : Triple Shelf) : Catalog :=
  cache fun j => pack (sheets neg j.val t s)

structure Source where
  t : Triple Library
  s : Triple Shelf
  pos : Catalog
  neg : Catalog

def prepare (t : Triple Library) (s : Triple Shelf) : Source :=
  ⟨t,s,catalog false t s,catalog true t s⟩

def load (f : Bool → Triple Library) (J : Edges.Store) :=
  save2 fun b => prepare (f b) (J.get b)

end N18.Radial.Fast.ShortProduct.Banks
