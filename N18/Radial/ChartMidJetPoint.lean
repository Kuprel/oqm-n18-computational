import N18.Radial.ChartMidJetScalar

namespace N18.Radial.Fast.ShortProduct.Lanes

open Refine

@[inline] def step (a x : UInt64) := (x+a/x) >>> 1

def candidate (n : Nat) :=
  let k := n >>> 22
  let a := k.toUInt64
  let v := (1:UInt64) <<< (k.log2/2+1).toUInt64
  let p := step a (step a (step a (step a (step a (step a v)))))
  let q := (if p*p ≤ a then p else p-1) <<< 11
  (q + (n.toUInt64-q*q)/(q+q)).toNat

/-- Check the proposed integer square root with arbitrary precision. -/
def exactRoot (n : Nat) : Nat :=
  let r := candidate n
  if r*r ≤ n ∧ n < (r+1)*(r+1) then r else Nat.sqrt n

def root (x : Int) : Int := exactRoot (x*Word.unit).toNat

def descend (x : Word) : List Word → Word
  | [] => Word.zero
  | a::p =>
    let y := descend x p
    let z := (0:UInt64).toInt64
    if Bolt.nearby y then
      let l := floor (if z ≤ y.lo then x.lo else x.hi) y.lo
      let h := -floor (if y.hi ≤ z then -x.lo else -x.hi) y.hi
      Fused.addPair a l h
    else a.sumB (x.prod y)

def eval (x : Word) (p : List Word) :=
  if Fused.fixed x then descend x p else Bolt.eval x p

def run : Tree → Route → Word
  | .leaf _ p,d => eval d.here.clamp p
  | .node v l r,d =>
    match d with
    | .stop x => Tree.direct true (.node v l r) x
    | .full _ => v
    | .left _ e => run l e
    | .right _ e => run r e
    | .both _ a b => (run l a).hull (run r b)

def negative (t : Table) (r : Route) :=
  let z := run t.neg r
  if t.odd then z.oppB else z

def query (t : Table) : Scan → Word
  | .right r => run t.pos r
  | .left r => negative t r
  | .both p q => (run t.pos p).hull (negative t q)

def pair (v : Duo) (l : Lookup) :=
  let x := query v.base l.route
  let y := query v.dest l.route
  (interpolate l.left x y).hull (interpolate l.right x y)

def value (t : Triple Library) (l : Lookup) (z u : Word) :=
  acc (acc (pair t.base.val l) z (pair t.lat.val l)) u (pair t.axis.val l)

def measure (v : Duo) (l : Lookup) (a b : Edges.PairIndex) (q : Edges.Request) :=
  let x := Edges.fetch v.base a q
  let y := Edges.fetch v.dest b q
  Values.mk ((interpolate l.left x y).hull (interpolate l.right x y)) y

def read (t : Library) (s : Edges.Shelf) (l : Lookup) (q : Edges.Request) :=
  let u := measure t.val l s.v₀ s.v₁ q
  let v := measure t.dx l s.x₀ s.x₁ q
  let z := measure t.dxx l s.xx₀ s.xx₁ q
  let c := acc (Edges.fetch t.dc s.c q) l.w u.dest
  let cx := acc (Edges.fetch t.dcx s.cx q) l.w v.dest
  Partials.mk u.mix v.mix z.mix c cx u.dest v.dest

def sample (t : Triple Library) (s : Triple Edges.Shelf) (l : Lookup) (q : Edges.Request) :=
  Triple.mk (read t.base s.base l q) (read t.lat s.lat l q) (read t.axis s.axis l q)

def hull (P : Triple Partials) (z u : Word) (f : Partials → Word) :=
  acc (acc (f P.base) z (f P.lat)) u (f P.axis)

def bounds (P : Triple Partials) (z u : Word) :=
  Partials.mk (hull P z u Partials.v) (hull P z u Partials.x) (hull P z u Partials.xx)
    (hull P z u Partials.c) (hull P z u Partials.cx) (hull P z u Partials.w) (hull P z u Partials.wx)

def normal (a : Word) :=
  let v := Word.one.subB (mul a a)
  (Word.pack (root (max 0 v.a)) (root v.b + 1)).clamp

def project (A : Anchor) (d : Attitude) :=
  (acc (mul d.u A.z) (mul d.H A.l) A.y).intersect Word.one.sym

def nearbyX (x r : Word) :=
  x.near ((mul r (normal x)).sumB (mul r r).half)

def bend2 (d : Locked.Axis) (x xx v w : Word) :=
  let m := acc (mul (mul xx d.dx) d.dx) x d.ddx
  let n := mul (mul w d.dz) d.dx
  let k := mul v d.ddz
  ((m.sumB n).sumB n).sumB k

def motion (F : Frame) (y p x : Word) :=
  let B := F.B
  let a := B.w.α
  let b := B.w.φ
  let m := normal x
  let w := mul B.u B.l
  let q := mul B.H B.z
  let r := mul B.H B.l
  let c := (w.subB (mul q y)).closer m
  let t := (mul (mul B.H.oppB B.l) p).closer m
  let s := (q.subB (mul w y)).closer m
  let aa := mul a a
  let i := Locked.Axis.mk (mul c a) (mul x.oppB aa) (F.dz (true,false)) (mul B.z.oppB aa)
  let j := Locked.Axis.mk (mul t b) (Word.zero.subB (mul (mul r y) (mul b b)))
    (F.dz (true,true)) Word.zero
  let d := save2 fun v =>
    let k := (false,v)
    let dx := mul s (F.v k)
    let ddx := acc (mul (F.u k k) B.z) (mul (F.h k k) B.l) y
    Sparse.Shift.mk dx ddx (if v then F.dw k else B.w.c) (F.du k) (F.u k k)
  Sparse.Motion.mk ⟨j,i⟩ d (F.w (false,true) (false,true))

def bend (d : Sparse.Shift) (w : Bool) (B : Partials) (P : Partials) :=
  let m := acc (mul (mul P.xx d.dx) d.dx) P.x d.ddx
  let n := mul (acc (mul (if w then P.wx else P.cx) d.dp) B.x d.du) d.dx
  let a := mul B.v d.ddu
  let b := mul (mul (if w then B.w else B.c) d.dp) d.du
  ((m.sumB n).sumB n).sumB ((a.sumB b).sumB b)

def tensor (d : Sparse.Motion) (B : Triple Partials) (P : Partials) : Four Word :=
  let f := save2 fun j => bend2 (d.planar.get j) P.x P.xx B.lat.v B.lat.x
  let u := acc (bend d.polar.t true B.axis P) P.w d.ddw
  let v := bend d.polar.f false B.axis P
  ⟨f,⟨u,v⟩⟩

end N18.Radial.Fast.ShortProduct.Lanes
