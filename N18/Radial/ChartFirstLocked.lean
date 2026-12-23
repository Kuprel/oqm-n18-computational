import N18.Radial.ChartFirstPackedEngine

namespace N18.Radial.Fast.Refine.Locked

/-- Check the longitude-independent coefficients once for each frozen row. -/
def idle (F : Frame) (i : Pair) :=
  (F.v i).isZero && (F.h i i).isZero && (F.u i i).isZero && (F.w i i).isZero &&
  (F.B.w.dc i).isZero && (F.dw i).isZero && (F.du i).isZero &&
  (i.1 || (F.dz i).isZero)

def locked (F : Frame) :=
  idle F (false,false) && idle F (false,true) && idle F (true,false) && idle F (true,true)

structure Axis where
  dx : Word
  ddx : Word
  dz : Word
  ddz : Word

def adjust (x : Word) := ((x.add Word.zero).add Word.zero).add Word.zero

def axes (F : Frame) (y p x : Word) :=
  let B := F.B
  let a := B.w.α
  let b := B.w.φ
  let e := x.normal
  let c := ((B.u.prod B.l).sub ((B.H.prod B.z).prod y)).closer e
  let t := ((B.H.opp.prod B.l).prod p).closer e
  let i := ((c.prod a).add Word.zero).add Word.zero
  let j := (Word.zero.add (t.prod b)).add Word.zero
  let s := adjust (((x.opp.prod (a.prod a)).add Word.zero).sub Word.zero)
  let v := adjust (Word.zero.sub (((B.H.prod B.l).prod y).prod (b.prod b)))
  Two.mk (Axis.mk j v (F.dz (true,true)) Word.zero)
    (Axis.mk i s (F.dz (true,false)) (B.z.opp.prod (a.prod a)))

def bend (d : Axis) (x xx v w : Word) :=
  let m := ((xx.prod d.dx).prod d.dx).add (x.prod d.ddx)
  let n := ((Word.zero.add (w.prod d.dz)).add Word.zero).prod d.dx
  let k := ((v.prod d.ddz).add Word.zero).add Word.zero
  ((((m.add n).add n).add k).add Word.zero).add Word.zero

def derivative (t : Library) (s : Edges.Shelf) (l : Lookup) (p : Edges.Request) :=
  let x := (Edges.measure t.dx l s.x₀ s.x₁ p).mix
  let z := (Edges.measure t.dxx l s.xx₀ s.xx₁ p).mix
  Two.mk x z

def estimate (F : Frame) (D : Two Axis) (l : Lookup) (q : Edges.Request)
    (t : Triple Library) (s : Triple Edges.Shelf) :=
  let a := derivative t.base s.base l q
  let b := derivative t.lat s.lat l q
  let c := derivative t.axis s.axis l q
  let v := (Edges.measure t.lat.val l s.lat.v₀ s.lat.v₁ q).mix
  let x := (a.t.add (F.B.z.prod b.t)).add (F.B.u.prod c.t)
  let z := (a.f.add (F.B.z.prod b.f)).add (F.B.u.prod c.f)
  let h := save2 fun j => bend (D.get j) x z v b.t
  Enclosure.mk Word.zero (fun _ => Word.zero) (fun i _ => if i.1 then h.get i.2 else Word.zero)

def column (F : Frame) (flag : Bool) (A : Anchor) (r y p : Word) :=
  let x := A.project F.p
  let u := x.near ((r.prod x.normal).add (r.prod r).half)
  let k := { F.first with route := scan x }
  let l := { F.next with route := scan u }
  let q := Edges.request l.route
  let read := if flag then estimate F (axes F y p u) l q else
    let G := F.refresh y p u
    fun t s => Edges.bound G t s l q
  fun (t : Triple Library) s => Corners.mk (t.value k A.z F.p.u) (read t s)

def flags (U : RowFrame) := save2 fun a => locked (U.frames.get a)

def vertex (U : RowFrame) (J : Edges.Store) (K : Two Bool) (y ny : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let e := Word.point R.W.φ.b
  let z := y.near e
  let p := ny.near e
  let C := save2 fun a => column (U.frames.get a) (K.get a) A R.r z p
  let x := save2 fun b =>
    let t := R.sw.source b
    save2 fun a => C.get a t (J.get b)
  save4 fun g => save2 fun a => noLoss A R.W g a ((x.get g.1).get a)

def field {r : Fin 13 → Nat} {c : Nat}
    (D : Board r c) (A : Input) (b t : Word) (J : Edges.Store) : Signed r c :=
  let N := cache fun i => (D.x.get i).normal
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row false ((l.get j).line b t) w).freeze
      let K := flags row
      cache fun k => vertex row J K (D.x.get k) (N.get k)

variable {n k : Nat} {r : Fin 13 → Nat}

def atPoint (dual : Bool) (D : Board (fun i => r i+1) (k+1)) (U : Reserve)
    (dy : Cache 13 Word) (I : Input) (J : Edges.Store) (M : Market) (W : Sheet 1)
    (c t : Word) (P : Sheet (n+1)) (extra : Bool) (depth q : Nat)
    (gamma : Word) (fits : Int → Bool) :=
  PackedCost.score dual D U dy M W (field D I c t J) P extra depth q gamma fits

end N18.Radial.Fast.Refine.Locked
