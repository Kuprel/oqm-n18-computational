import N18.Radial.ChartFastRowCosts

namespace N18.Radial.Fast


/- On a complete tree a coarse query uses only the hulls on its two edges. -/
namespace Edges

def size : Nat → Nat
  | 0 => 1
  | n+1 => let a := size n; 1 + a + a

def whole (n : Nat) : Route → Bool
  | .full _ => true
  | .stop _ => n == 0
  | _ => false

def border (suffix : Bool) : Nat → Route → Option Nat
  | _, .full _ => some 0
  | n, .stop _ => if n == 0 then some 0 else none
  | 0, _ => none
  | n+1, .left _ l => if suffix then none else (border suffix n l).map (1+·)
  | n+1, .right _ r => if suffix then (border suffix n r).map (1+·) else none
  | n+1, .both _ l r =>
    let f := fun i => 1 + size n + i
    if suffix then
      if whole n r then (border suffix n l).map f else none
    else if whole n l then (border suffix n r).map f else none

inductive Mark where
  | full
  | left (l : Mark)
  | right (r : Mark)
  | both (i j : Nat)
  | slow (p : Route)

def mark : Nat → Route → Mark
  | 0, p => if whole 0 p then .full else .slow p
  | _+1, .full _ => .full
  | _+1, .stop x => .slow (.stop x)
  | n+1, .left _ l => .left (mark n l)
  | n+1, .right _ r => .right (mark n r)
  | n+1, .both x l r =>
    match border true n l, border false n r with
    | some i, some j => .both i j
    | _, _ => .slow (.both x l r)

inductive Index where
  | tip
  | node (ls rs : Array Word) (l r : Index)

structure Compiled where
  val : Word
  pre : Array Word
  post : Array Word
  ix : Index

def Compiled.step (v : Word) (l r : Compiled) : Compiled :=
  let p := #[v] ++ l.pre ++ r.pre.map (fun x => l.val.hull x)
  let q := #[v] ++ r.post ++ l.post.map (fun x => x.hull r.val)
  ⟨v,p,q,.node l.post r.pre l.ix r.ix⟩

def prepare : Nat → Tree → Option Compiled
  | 0, .leaf v _ => some ⟨v,#[v],#[v],.tip⟩
  | n+1, .node v l r => do
    let a ← prepare n l
    let b ← prepare n r
    return a.step v b
  | _, _ => none

def run : Tree → Index → Mark → Word
  | t, _, .slow p => t.run false p
  | .leaf v _, _, _ => v
  | .node v _ _, _, .full => v
  | .node _ l _, .node _ _ a _, .left p => run l a p
  | .node _ _ r, .node _ _ _ b, .right p => run r b p
  | .node _ _ _, .node ls rs _ _, .both i j =>
    (ls[i]?.getD Word.zero).hull (rs[j]?.getD Word.zero)
  | _, _, _ => Word.zero

end Edges
end N18.Radial.Fast
