import N18.Radial.ChartMidDeltas

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Sector

structure Edge where
  a : Int
  b : Int
  left : Circle
  right : Circle

def shot (A : Axis) (t v : Circle) :=
  let p := A.project t.sin (product t.cos v.cos)
  Peak.mk (p-64) (p+64)

def drift (x : Edge) := up ((x.b-x.a+26)^2) (8*unit)

def pad (J : Peak) (n : Int) : Peak := ⟨J.lo-n,J.hi+n⟩

def projected (A : Axis) (x y : Edge) :=
  let l := (shot A x.left y.left).join (shot A x.left y.right)
  let r := (shot A x.right y.left).join (shot A x.right y.right)
  pad (l.join r) (drift x + drift y)

def crossed (I : Peak) (x : Int) := decide (I.lo ≤ x + 144115189 ∧ x - 144115189 ≤ I.hi)

def divides (I : Peak) :=
  crossed I (-unit*37/40) || crossed I (-unit/2) || crossed I 0 ||
    crossed I (unit/2) || crossed I (unit*37/40)

def tests (a b : Axis) (x y : Edge) :=
  divides (projected a x y) || divides (projected b x y)

def search (p : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0,l,_ => l
  | n+1,l,r =>
    let m := (l+r)/2
    if p m then search p n m r else search p n l m

structure Window where
  first : Nat
  size : Nat

def range (R : Raster) (I : Peak) :=
  let j := search (fun k => decide (I.hi ≤ R.key k - 4)) 12 0 4096
  let k := 4096 - search (fun k => decide (R.key (4096-k) + 4 ≤ I.lo)) 12 0 4096
  Window.mk j (max 1 (k-j))

def fields (R : Raster) (x y : Edge) :=
  let t := save2 fun a => projected (R.axis.get a) x y
  save2 fun a => range R (t.get a)

def bound (R : Raster) (x : Edge) (d : Window) (s a : Bool) :=
  let p := Peak.scan R a s x.left.sin x.right.sin d.first d.size
  pad (pad p 69000) 11000000000000

def settle (R : Raster) (x : Edge) (D : Two Window) (p : Pair) (c : Bool → Bool) :=
  let b := fun a =>
    if c a then
      let h := bound R x (D.get a) p.1 a
      if p.2 then h else Peak.mk (-h.hi) (-h.lo)
    else Peak.mk 0 0
  let f := b true
  let g := b false
  Peak.mk (f.lo+g.lo) (f.hi+g.hi)

def admissible (a : Int) (G : Matrix9) : Bool :=
  decide (1441151880759 ≤ a ∧ ∀ i j, -(257*unit) ≤ get9 G i j ∧ get9 G i j ≤ 257*unit)

end Sector

end N18.Radial.MidCalc
