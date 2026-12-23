import N18.Radial.ChartTinyDeltaMidpoint

namespace N18.Radial.TinyNative.Delta.Quay
open Rank Sweep Midpoint

def high (s : Int) (c : Control) := c.b*s-c.a

def lead (s : Int) : List Cluster → Int → Int
  | [],r => r
  | t::ts,r =>
    match t.body with
    | [] => lead s ts r
    | c::_ => lead s ts (if c.a < 0 then r else max r (high s c))

def scan (s d : Int) : List Control → Int → Int
  | [],r => charge r d
  | c::cs,r =>
    if c.a < 0 then -1 else scan s d cs (max r (high s c))

def walk (s d : Int) : List Cluster → Int → Int
  | [],r => r
  | t::ts,r =>
    let u := r*d
    let y := if 0 ≤ t.box.a && high s t.box ≤ u then r else scan s d t.body u
    if 0 ≤ y then walk s d ts y else -1

@[noinline] def amount (l v : Int) (ps : List Cluster) :=
  let s := v*l
  let d := scale^2*l^2
  walk s d ps (charge (lead s ps 0) d)

def rate (l h v : Int) (e : Tide.Table) :=
  if 0 < l ∧ l = h ∧ 0 ≤ v then amount l v e.stable.schedule else Tide.rate l h v e

def raw (v : Vec) (u : Values) (G : Shelf Tide.Table) (l : Int) (s : Segment) :=
  create fun i => rate l s.high (Rank.price v u s i) (entry G i)

def marks (v : Vec) (M : Model) (w a : Values) (G : Shelf Tide.Table)
    (l : Int) (s : Segment) :=
  let z := raw v M.u G l s
  create fun i => min (entry z i) (Bound.broad (entry w i) (entry M.D i) (entry a i)
    (entry M.u i - s.eta * tariff v true i.1))

def passed (v : Vec) (M : Model) (w a : Values) (gs : Shelf Tide.Table) (l : Int) (s : Segment) :=
  let picked := decide (0 < l ∧ 0 < s.high)
  let c := if picked then sample l s else s
  let k := if picked then c.high else l
  let r := marks v M w a gs k c
  let z := spends r
  every (fun i => decide (0 ≤ entry r i)) &&
    decide (0 ≤ c.eta ∧ z ≤ 1 ∧ 2*c.eta*(27/2000) ≤ (1-z)*toQ k) &&
    (!picked || safe l s.high k c.eta z)

def covers (v : Vec) (M : Model) (w a : Values) (gs : Shelf Tide.Table) : Int → List Segment → Bool
  | _,[] => false
  | l,s::ss =>
    passed v M w a gs l s && (decide (s.high ≤ 0) || covers v M w a gs s.high ss)

def certify (U : Cells) (v : Vec) (M : Model) (w a : Values) (es : Shelf Curve.Data) (ss : List Segment) :=
  accepts U M.D M.u (factor U M.D M.u) &&
    every (fun i => (entry es i).stable.valid) && covers v M w a (Tide.guides es) 0 ss



end N18.Radial.TinyNative.Delta.Quay
