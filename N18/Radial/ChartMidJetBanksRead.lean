import N18.Radial.ChartMidJetBanks

namespace N18.Radial.Fast.ShortProduct.Banks

open Edges DirectPath

def joined (neg : Bool) (t : Table) (x y : Word) :=
  let z := x.hull y
  if neg && t.odd then z.opp else z

def read (neg : Bool) (l : Lookup) (t : Library) (p q : Octet Word) :=
  let x := joined neg t.val.dest p.v₁ q.v₁
  let y := joined neg t.dx.dest p.x₁ q.x₁
  let v := Ramp.blend l (joined neg t.val.base p.v₀ q.v₀) x
  let d := Ramp.blend l (joined neg t.dx.base p.x₀ q.x₀) y
  let z := Ramp.blend l (joined neg t.dxx.base p.xx₀ q.xx₀)
    (joined neg t.dxx.dest p.xx₁ q.xx₁)
  let c := Fused.acc (joined neg t.dc p.c q.c) l.w x
  let cx := Fused.acc (joined neg t.dcx p.cx q.cx) l.w y
  Partials.mk v d z c cx x y

def collect (neg : Bool) (l : Lookup) (t : Triple Library) (p q : Deck) :=
  Triple.mk (read neg l t.base p.base q.base)
    (read neg l t.lat p.lat q.lat) (read neg l t.axis p.axis q.axis)

def fast (x : Source) (l : Lookup) (q : Request) (neg : Bool) (e : Junction) :=
  if hk : e.key < 2048 then
    let u := (if neg then x.neg else x.pos).get ⟨e.key,hk⟩
    if hw : e.l < u.n ∧ e.r < u.n then
      collect neg l x.t (u.l.get ⟨e.l,hw.1⟩) (u.r.get ⟨e.r,hw.2⟩)
    else Ramp.sample x.t x.s l q
  else Ramp.sample x.t x.s l q

def sample (x : Source) (l : Lookup) (q : Request) (e : Option Junction) :=
  match q,e with
  | .left .., some i => fast x l q true i
  | .right .., some i => fast x l q false i
  | _, _ => Ramp.sample x.t x.s l q

end N18.Radial.Fast.ShortProduct.Banks
