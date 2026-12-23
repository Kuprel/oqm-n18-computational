import N18.Radial.ChartFirstShortProbe

namespace N18.Radial.Fast.ShortProduct.Static

open Refine

def axes (F : Frame) (y p x : Word) :=
  let B := F.B
  let a := B.w.α
  let b := B.w.φ
  let e := normal x
  let c := ((mul B.u B.l).sub (mul (mul B.H B.z) y)).closer e
  let t := (mul (mul B.H.opp B.l) p).closer e
  let i := mul c a
  let j := mul t b
  let s := mul x.opp (mul a a)
  let v := Word.zero.sub (mul (mul (mul B.H B.l) y) (mul b b))
  Two.mk (Locked.Axis.mk j v (F.dz (true,true)) Word.zero)
    (Locked.Axis.mk i s (F.dz (true,false)) (mul B.z.opp (mul a a)))

def bend (d : Locked.Axis) (x xx v w : Word) :=
  let m := (mul (mul xx d.dx) d.dx).add (mul x d.ddx)
  let n := mul (mul w d.dz) d.dx
  let k := mul v d.ddz
  ((m.add n).add n).add k

def derivative (t : Library) (s : Edges.Shelf) (l : Lookup) (p : Edges.Request) :=
  let x := (measure t.dx l s.x₀ s.x₁ p).mix
  let z := (measure t.dxx l s.xx₀ s.xx₁ p).mix
  Two.mk x z

def estimate (F : Frame) (D : Two Locked.Axis) (l : Lookup) (q : Edges.Request)
    (t : Triple Library) (s : Triple Edges.Shelf) :=
  let a := derivative t.base s.base l q
  let b := derivative t.lat s.lat l q
  let c := derivative t.axis s.axis l q
  let v := (measure t.lat.val l s.lat.v₀ s.lat.v₁ q).mix
  let x := (a.t.add (mul F.B.z b.t)).add (mul F.B.u c.t)
  let z := (a.f.add (mul F.B.z b.f)).add (mul F.B.u c.f)
  let h := save2 fun j => bend (D.get j) x z v b.t
  Enclosure.mk Word.zero (fun _ => Word.zero) (fun i _ => if i.1 then h.get i.2 else Word.zero)

def column (F : Frame) (flag : Bool) (A : Anchor) (r y p : Word) :=
  let x := project A F.p
  let u := nearbyX x r
  let k := { F.first with route := scan x }
  let l := { F.next with route := scan u }
  let q := Edges.request l.route
  let read := if flag then estimate F (axes F y p u) l q else
    let G := F.refresh y p u
    fun t s => Edges.bound G t s l q
  fun (t : Triple Library) s => Corners.mk (value t k A.z F.p.u) (read t s)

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
  let N := cache fun i => normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row false ((l.get j).line b t) w).freeze
      let K := Locked.flags row
      cache fun k => vertex row J K (D.x.get k) (N.get k)

variable {n k : Nat} {r : Fin 13 → Nat}

def atPoint (dual : Bool) (D : Board (fun i => r i+1) (k+1)) (U : Reserve)
    (dy : Cache 13 Word) (I : Input) (J : Edges.Store) (M : Market) (W : Sheet 1)
    (c t : Word) (P : Sheet (n+1)) (extra : Bool) (depth q : Nat)
    (gamma : Word) (fits : Int → Bool) :=
  PackedCost.score dual D U dy M W (field D I c t J) P extra depth q gamma fits

end N18.Radial.Fast.ShortProduct.Static
