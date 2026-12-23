import N18.Radial.ChartMidRack

namespace N18.Radial.Fast.ShortProduct.Rack

abbrev Deck := Triple Block

@[inline] def ready (p : @& Deck) := p.base.valid && p.lat.valid && p.axis.valid

def lay (s : Bool) (t : @& Triple Library) (p : @& Banks.Deck) : Deck :=
  ⟨pack s t.base p.base,pack s t.lat p.lat,pack s t.axis p.axis⟩

def collect (l : @& Lookup) (p q : @& Deck) :=
  Triple.mk (read l p.base q.base) (read l p.lat q.lat) (read l p.axis q.axis)

structure Slot where
  n : Nat
  l : Cache n Deck
  r : Cache n Deck

def slot (s : Bool) (t : @& Triple Library) (u : @& Banks.Slot) : Slot :=
  ⟨u.n,cache fun i => lay s t (u.l.get i),cache fun i => lay s t (u.r.get i)⟩

structure Catalog where
  base : Couplet.Catalog
  table : Two (Cache 2048 Slot)

def index (v : Couplet.Catalog) : Catalog :=
  let x := v.material.around
  ⟨v,save2 fun s => cache fun i => slot s x.t ((if s then x.neg else x.pos).get i)⟩

@[noinline] def prepare (J : Two Couplet.Catalog) : Two Catalog := ⟨index J.t,index J.f⟩

def adjacent (l : @& Lookup) (s : Bool) (r : @& Thunk Route)
    (e : @& Option DirectPath.Junction) (v : @& Catalog) :=
  let fallback := fun _ : Unit => Shortcuts.adjacent l s r e v.base.material.around
  match e with
  | none => fallback ()
  | some k =>
    if hk : k.key < 2048 then
      let u := (v.table.get s).get ⟨k.key,hk⟩
      if h : k.l < u.n ∧ k.r < u.n then
        let p := u.l.get ⟨k.l,h.1⟩
        let q := u.r.get ⟨k.r,h.2⟩
        if ready p && ready q && good l then collect l p q else fallback ()
      else fallback ()
    else fallback ()

def interval (l : Lookup) (neg : Bool) (x : Word) :=
  let r := Thunk.mk fun _ => Fused.path 11 x
  let e := Trunk.fork x
  adjacent l neg r e

def second (l : Lookup) (x : Word) : Catalog → Triple Partials :=
  if 0 ≤ x.a then interval l false x
  else if x.b ≤ 0 then interval l true x.oppB
  else
    let v := { l with route := Fused.scan x }
    let q := Edges.request v.route
    let e := DirectPath.hint q
    fun a => Banks.sample a.base.material.around v q e

end N18.Radial.Fast.ShortProduct.Rack
