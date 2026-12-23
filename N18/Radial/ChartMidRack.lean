import N18.Radial.ChartMidShopField

namespace N18.Radial.Fast.ShortProduct.Rack

open Banks (Octet)

structure Block where
  valid : Bool
  a₀ : Int64
  a₁ : Int64
  b₀ : Int64
  b₁ : Int64
  c₀ : Int64
  c₁ : Int64
  d₀ : Int64
  d₁ : Int64
  e₀ : Int64
  e₁ : Int64
  f₀ : Int64
  f₁ : Int64
  g₀ : Int64
  g₁ : Int64
  h₀ : Int64
  h₁ : Int64

@[inline] def low (s : Bool) (t : @& Table) (x : @& Word) :=
  if s && t.odd then -x.hi else x.lo

@[inline] def high (s : Bool) (t : @& Table) (x : @& Word) :=
  if s && t.odd then -x.lo else x.hi

def pack (s : Bool) (t : @& Library) (p : @& Octet Word) : Block :=
  let ok := (Bolt.nearby p.v₀ && Bolt.nearby p.v₁) && (Bolt.nearby p.x₀ && Bolt.nearby p.x₁) &&
    ((Bolt.nearby p.xx₀ && Bolt.nearby p.xx₁) && (Bolt.nearby p.c && Bolt.nearby p.cx))
  ⟨ok,
    low s t.val.base p.v₀,high s t.val.base p.v₀,
    low s t.val.dest p.v₁,high s t.val.dest p.v₁,
    low s t.dx.base p.x₀,high s t.dx.base p.x₀,
    low s t.dx.dest p.x₁,high s t.dx.dest p.x₁,
    low s t.dxx.base p.xx₀,high s t.dxx.base p.xx₀,
    low s t.dxx.dest p.xx₁,high s t.dxx.dest p.xx₁,
    low s t.dc p.c,high s t.dc p.c,
    low s t.dcx p.cx,high s t.dcx p.cx⟩

@[inline] def box (a b c d : Int64) : Word := ⟨min a c,max b d,none⟩

@[inline] def good (l : @& Lookup) :=
  Bolt.nearby l.left.p && Bolt.nearby l.left.q && Bolt.nearby l.right.p && Bolt.nearby l.right.q

@[inline] def mix (l : @& Lookup) (x y : @& Word) : Word :=
  ⟨min (Blend.below l.left x y) (Blend.below l.right x y),
    max (Blend.above l.left x y) (Blend.above l.right x y),none⟩

def read (l : @& Lookup) (p q : @& Block) : Partials :=
  let a := box p.a₀ p.a₁ q.a₀ q.a₁
  let b := box p.b₀ p.b₁ q.b₀ q.b₁
  let c := box p.c₀ p.c₁ q.c₀ q.c₁
  let d := box p.d₀ p.d₁ q.d₀ q.d₁
  let e := box p.e₀ p.e₁ q.e₀ q.e₁
  let f := box p.f₀ p.f₁ q.f₀ q.f₁
  let g := box p.g₀ p.g₁ q.g₀ q.g₁
  let h := box p.h₀ p.h₁ q.h₀ q.h₁
  ⟨mix l a b,mix l c d,mix l e f,Lanes.acc g l.w b,Lanes.acc h l.w d,b,d⟩

end N18.Radial.Fast.ShortProduct.Rack
