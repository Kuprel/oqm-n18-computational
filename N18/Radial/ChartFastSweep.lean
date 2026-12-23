import N18.Radial.ChartFastCost

namespace N18.Radial.Fast


def memo2 {A : Type} (f : Bool → A) : Bool → A :=
  let p := f true
  let q := f false
  fun b => if b then p else q

structure Sweep where
  d : Word
  source : Bool → Triple Library
  rates : Pair → Rates
  delta : Pair → Int

structure Corners where
  v : Word
  e : Enclosure

def Corners.charge (x : Bool → Corners) (s : Bool) (top : Bool) (R : Rates)
    (A : Anchor) (W : Sizes) (δ : Int) :=
  let v := Enclosure.bill fun j => (x j).v.flip s
  let e := Enclosure.demand fun j => (x j).e.signed s
  if top then v + e.fine
  else (e.sub (R.bound A W)).bottom ((R.val A).a - v) δ

def Sweep.run (F : Sweep) (top : Bool) (A : Anchor) (W : Sizes)
    (P : Bool → Attitude) (r : Word) : Pair → Int :=
  let S := memo2 fun a => sample A W a F.d (P a) r
  let x := memo2 fun b =>
    let t := F.source b
    memo2 fun a => Corners.mk ((S a).value t A.z) ((S a).bound t)
  fun g => Corners.charge (x g.1) g.2 top (F.rates g) A W (F.delta g)

structure Line where
  c : Word
  t : Word
  z : Word
  l : Word

def Line.anchor (L : Line) (y : Word) : Anchor := ⟨L.c,L.t,L.z,L.l,y⟩

def Sweep.line (F : Sweep) (top : Bool) (L : Line) (W : Sizes) : Word → Pair → Int :=
  let U := L.anchor Word.zero
  let p := memo2 U.attitude
  let r := U.reach W
  fun y => F.run top (L.anchor y) W p r

end N18.Radial.Fast
