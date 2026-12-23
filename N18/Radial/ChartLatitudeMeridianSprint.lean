import N18.Radial.ChartLatitudeMeridianWave

namespace N18.Radial.TinyNative.Delta.Meridian.Sprint
open Shifted

@[noinline] def step (t : Vec) (U : Cells) (l r : Rat)
    (w : Axis → Rat) (s : Route.State) : Route.State :=
  let m := s.bound.get
  let p := Vault.quotes t U m
  let a := Bill.step s.aside p.get
  let u := tabulate (Vault.select m (fun i => min (m i) (a.1.get i)))
  let p' := Vault.quotes t U u.get
  let z := Wave.step (Balance.pair p'.get w l r) s.main
  let v := Vault.select (fun i => min (m i) (z.1.get i)) u.get
  ⟨tabulate (fun i => Vault.round (v i)),z.2,a.2⟩

def loop (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → Rat) : Nat → Route.State
  | 0 => Route.start c b
  | n+1 => step t U b.left b.right w (loop t c U b w n)

def finish (U : Cells) (l r : Rat) (w : Axis → Rat) (s : Route.State) :=
  let f := Vault.finalPrices U s.bound.get
  Balance.clear (Balance.pair f.val w l r) s.main

@[noinline] def accept (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → Rat) (n : Nat) :=
  finish U b.left b.right w (loop t c U b w n)

end N18.Radial.TinyNative.Delta.Meridian.Sprint
