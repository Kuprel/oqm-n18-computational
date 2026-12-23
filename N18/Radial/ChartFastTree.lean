import N18.Radial.ChartFastOps

namespace N18.Radial.Fast


def evaluate (x : Word) : List Word → Word
  | [] => Word.zero
  | a::p => a.add (x.prod (evaluate x p))

inductive Tree where
  | leaf (v : Word) (p : List Word)
  | node (v : Word) (l r : Tree)

def Tree.direct (fine : Bool) : Tree → Word → Word
  | .leaf v p,B => if fine then evaluate B.clamp p else v
  | .node v l r,B =>
    if B.spans then v else
    let T := B.two
    if T.goesLeft then l.direct fine T
    else if T.goesRight then r.direct fine (T.sub Word.one)
    else (l.direct fine T).hull (r.direct fine (T.sub Word.one))

inductive Route where
  | stop (b : Word)
  | full (b : Word)
  | left (b : Word) (r : Route)
  | right (b : Word) (r : Route)
  | both (b : Word) (l r : Route)

def path : Nat → Word → Route
  | 0,x => .stop x
  | n+1,x =>
    if x.spans then .full x else
    let y := x.two
    if y.goesLeft then .left x (path n y)
    else if y.goesRight then .right x (path n (y.sub Word.one))
    else .both x (path n y) (path n (y.sub Word.one))

def Route.here : Route → Word
  | .stop x | .full x | .left x _ | .right x _ | .both x _ _ => x

def Tree.run (fine : Bool) : Tree → Route → Word
  | .leaf v p,d => if fine then evaluate d.here.clamp p else v
  | .node v l r,d =>
    match d with
    | .stop x => Tree.direct fine (.node v l r) x
    | .full _ => v
    | .left _ e => l.run fine e
    | .right _ e => r.run fine e
    | .both _ a b => (l.run fine a).hull (r.run fine b)

structure Table where
  pos : Tree
  neg : Tree
  odd : Bool

inductive Scan where
  | left (r : Route)
  | right (r : Route)
  | both (p q : Route)

def scan (x : Word) : Scan :=
  if 0 ≤ x.a then .right (path 11 x)
  else if x.b ≤ 0 then .left (path 11 x.opp)
  else .both (path 11 x) (path 11 x.opp)

def Table.negative (A : Table) (fine : Bool) (r : Route) :=
  let z := A.neg.run fine r
  if A.odd then z.opp else z

def Table.query (A : Table) (fine : Bool) : Scan → Word
  | .right r => A.pos.run fine r
  | .left r => A.negative fine r
  | .both p q => (A.pos.run fine p).hull (A.negative fine q)

end N18.Radial.Fast
