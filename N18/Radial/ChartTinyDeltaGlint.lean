import N18.Radial.ChartTinyDeltaCurrent

namespace N18.Radial.TinyNative.Delta


namespace Glint

def ratios (f z : Fast.Word) : Factor :=
  let a := Fast.Word.one.sub (f.prod f)
  let b := Fast.Word.one.sub (z.prod z)
  let h := a.prod b.positive
  ⟨decide (0 < b.a),max 0 h.a,max 0 h.b⟩

def tune (v : Weights) : Rat :=
  let x := (v.low+v.high)/2
  max (1/10000) (toQ (((1-x)/max x (1/10000))*scale).floor)

def shift (r : Factor) (q : Rat) : Factor :=
  ⟨r.use,r.lo+((-(r.hi:Rat))/q).floor,r.hi⟩

def special (r : Factor) (j : Fin 3) := r.use && j = 1

def source (r : Factor) (q : Rat) (j : Fin 3) :=
  if special r j then shift r q else r

def index (r : Factor) (j : Fin 3) : Fin 3 :=
  if special r j then 2 else j

def weight (r : Factor) (q : Rat) (j : Fin 3) : Rat :=
  if special r j then q/2 else 1

def amounts (r : Factor) (q : Rat) (a : Arc) (k : Fast.Word) (L : Rat) : Row Rat :=
  Vector.ofFn fun j =>
    weight r q j * max 0
      (rat (((factorCost (source r q j) a (index r j)).prod k).prod (encode L)).b)

def sheet (D : Key → Node) (g : Base) (b : BandData) (l u : Rat) :=
  let P := sweepAt g b l u
  let e := P.mask D g b l u
  let m := amounts (ratios P.f P.z) (tune P.weights) b.a g.ik (u-l)
  Vane.Pane.mk { e with mass := m } (Vane.longitude P)

def loss (D : Key → Node) (g : Base) (b : BandData) (l u : Rat) : List Vane.Pane :=
  let f := firstY g b l u
  if l < f then [sheet D g b l f] else []

def panels (D : Key → Node) (g : Base) (ts : List Parcel) :=
  ts.flatMap fun y => loss D g y.b y.l y.u

open Directed

@[noinline] def prepay (x : Wind) (ts : List Parcel) :=
  let d := x.desk
  let u := Quick.Fees.chargeFor { d with kernel := x.full } ts
  let ps := panels d.nodes d.frame ts
  Current.prepare x.raw u ps

end Glint

end N18.Radial.TinyNative.Delta
