import N18.Radial.ChartMidMeridianLocker

namespace N18.Radial.TinyNative.Delta.Meridian.Tally
open Shifted

structure State where
  bound : Index Rat
  main : Locker.Ledger
  aside : Recall.Delta

@[noinline] def tick (t : Vec) (U : Cells) (l r : Rat)
    (w : Axis → Rat) (s : State) : State :=
  let m := s.bound.get
  let p := Vault.quotes t U m
  let a := Recall.step s.aside p.get
  let u := tabulate (Vault.select m (fun i => min (m i) (a.1.get i)))
  let p' := Vault.quotes t U u.get
  let z := Locker.step (Balance.pair p'.get w l r) s.main
  let v := Vault.select (fun i => min (m i) (z.1.get i)) u.get
  ⟨tabulate (fun i => Vault.round (v i)),z.2,a.2⟩

def loop (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → Rat) : Nat → State
  | 0 => ⟨Vault.initial c,Locker.start b.main,Recall.start b.aside⟩
  | n+1 => tick t U b.left b.right w (loop t c U b w n)

def finish (U : Cells) (l r : Rat) (w : Axis → Rat) (s : State) :=
  let f := Vault.finalPrices U s.bound.get
  Balance.clear (Balance.pair f.val w l r) (s.main.kept.map Locker.Note.cell)

@[noinline] def accept (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → Rat) (n : Nat) :=
  finish U b.left b.right w (loop t c U b w n)

end N18.Radial.TinyNative.Delta.Meridian.Tally
