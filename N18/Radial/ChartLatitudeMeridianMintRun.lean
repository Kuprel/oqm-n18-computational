import N18.Radial.ChartLatitudeMeridianMint

namespace N18.Radial.TinyNative.Delta.Meridian
open Shifted

namespace PlainMint
open Route

@[noinline] def step (bank : Mint.Board) (l r : Rat)
    (w : Axis → Rat) (s : State) : State :=
  let m := s.bound.get
  let p := Mint.quote bank m
  let a := Aside.step s.aside p.get
  let u := tabulate (Vault.select m (fun i => min (m i) (a.1.get i)))
  let p' := Mint.quote bank u.get
  let z := Front.step (Balance.pair p'.get w l r) s.main
  let v := Vault.select (fun i => min (m i) (z.1.get i)) u.get
  ⟨tabulate (fun i => Vault.round (v i)),z.2,a.2⟩

def loop (bank : Mint.Board) (c : Vec) (b : Balance.ListBook)
    (w : Axis → Rat) : Nat → State
  | 0 => start c b
  | n+1 => step bank b.left b.right w (loop bank c b w n)

@[noinline] def accept (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → Rat) (n : Nat) :=
  Route.finish U b.left b.right w (loop (Mint.board t U) c b w n)

end PlainMint

namespace FastMint
open Tally

@[noinline] def tick (bank : Mint.Board) (l r : Rat)
    (w : Axis → Rat) (s : State) : State :=
  let m := s.bound.get
  let p := Mint.quote bank m
  let a := Recall.step s.aside p.get
  let u := tabulate (Vault.select m (fun i => min (m i) (a.1.get i)))
  let p' := Mint.quote bank u.get
  let z := Locker.step (Balance.pair p'.get w l r) s.main
  let v := Vault.select (fun i => min (m i) (z.1.get i)) u.get
  ⟨tabulate (fun i => Vault.round (v i)),z.2,a.2⟩

def loop (bank : Mint.Board) (c : Vec) (b : Balance.ListBook)
    (w : Axis → Rat) : Nat → State
  | 0 => ⟨Vault.initial c,Locker.start b.main,Recall.start b.aside⟩
  | n+1 => tick bank b.left b.right w (loop bank c b w n)

@[noinline] def accept (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → Rat) (n : Nat) :=
  Tally.finish U b.left b.right w (loop (Mint.board t U) c b w n)

end FastMint

end N18.Radial.TinyNative.Delta.Meridian
