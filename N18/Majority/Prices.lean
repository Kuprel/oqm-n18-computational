import N18.Majority.Trace

/-!
# Upper sums for the price test

Integrate a maximum directly. For a node at which the price alone
covers the cost, the whole nonnegative offer term contributes. Store
the count and two first moments for these nodes. Keep the other
nontrivial nodes as a list shared by all price rows.
-/
namespace N18.Majority
open Harmonic

def up (n : Int) (d : Nat) := -((-n)/(d:Int))

def ker (s : Bool) (m : Model) (δ : Nat) (i : Place) (j : Pos) : Coeff :=
  let v := m.entry s i.1 j
  let scale (x : Int) := up (x*δ*100*weightDen) (M*reserveN i)
  let extra := if s then 0 else up ((δ:Int)*m.reserve*reserveN (j,false,false)) weightDen
  let b := (v.a:Int)-v.b
  let c := (v.d:Int)
  ⟨scale ((v.a:Int)+v.b+v.d) + 2 + extra,
   scale (if i.2.1 then -b else b),scale (if i.2.2 then c else -c)⟩

def interp (h : Hat) (f : Quote) : Coeff :=
  let a := f h.j.castSucc
  let b := f h.j.succ
  let step (x y : Int) := (x*h.l+y*h.r)/h.span
  let v := step a.b b.b
  let w := step a.c b.c
  ⟨step a.a b.a + 3 + up ((v.natAbs:Int)+w.natAbs) U,v,w⟩

def Coeff.size (f : Coeff) : Int := f.a + f.b.natAbs + f.c.natAbs

@[inline] def Coeff.val (a : Coeff) (v : Ray) : Int :=
  a.a*U + a.b*((v.x:Int)-U) + a.c*((v.y:Int)-U)

structure Rest where
  ray : Ray
  gap : Int

structure Summary where
  base : Int
  n : Nat
  x : Nat
  y : Nat
  live : List Rest
deriving Inhabited

def addPrice (f : Coeff) (r : Summary) : Int :=
  f.a*r.n*U + f.b*((r.x:Int)-r.n*U) + f.c*((r.y:Int)-r.n*U)

def record (q : Item) (limit w : Int) (b : Summary) : Summary :=
  let c := (q.cost : Int)
  if c ≤ w then
    ⟨b.base + w,b.n+1,b.x+q.node.ray.x,b.y+q.node.ray.y,b.live⟩
  else if c - w < limit then
    {b with base := b.base+c, live := ⟨q.node.ray,c-w⟩ :: b.live}
  else {b with base := b.base+c}

def collect (s : Bool) (limit : Int) (p : Coeff) (xs : List Item) : Summary :=
  xs.foldl (fun b q => record q limit (if s then 0 else up (p.val q.node.ray) U) b)
    ⟨0,0,0,0,[]⟩

def extraAt (p : Coeff) (r : Rest) : Int := max 0 (p.val r.ray - r.gap*U)

def invoice (n : Nat) (b : Summary) (p : Coeff) : Int :=
  up (b.base*U + addPrice p b + b.live.foldl (fun a r => a+extraAt p r) 0) (n*U)

abbrev Field := Sheet (Vector Coeff 34)
def kernels (s : Bool) (m : Model) (δ : Nat) : Field :=
  fillSheet (fun i => Vector.ofFn (ker s m δ i))
def priceAt (p : Hat) (g : Field) :=
  fillSheet (fun i => interp p (lookup g i).get)
def maxPrice (v : Place → Coeff) :=
  billed.foldl (fun a i => max a (v i).size) (0:Int)

abbrev Bill := Sheet Int
def addBill (s : Bool) (g : Field) (w : Quote) (a : Bill) (r : Row) : Bill :=
  let e := priceAt r.hat g
  let b := collect s (maxPrice (lookup e)) (interp r.hat w) r.items
  let n := r.items.length
  fillSheet fun i =>
    if i.1.val < 13 && i.1.val != 0 then lookup a i + (r.hat.w:Int)*invoice n b (lookup e i)
    else 0

def priceOK (δ : Nat) (w : Quote) (x y : Bill) : Bool :=
  billed.all fun i =>
    decide ((lookup x i + lookup y i - 6*(U:Int)*H)*M*reserveN i ≤
      6*(U:Int)*δ*weightDen*(w i.1).corner i.2)

end N18.Majority
