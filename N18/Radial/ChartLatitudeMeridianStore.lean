import N18.Radial.ChartLatitudeMeridianBalance

namespace N18.Radial.TinyNative.Delta.Meridian.Balance
open Shifted

structure ListBook where
  main : List Cell
  aside : List Meter.Bucket
  left : Rat
  right : Rat

@[noinline] def cache (D : Key → Node) (g : Base) (b : Journal.Book) : ListBook :=
  ⟨b.main.map (pack D),b.aside,rat g.c.a,rat g.c.b⟩

@[noinline] def settle (t : Vec) (U : Cells) (b : ListBook)
    (w m : Axis → Rat) :=
  let p := Vault.quotes t U m
  let a := (Meter.tally b.aside (Meter.series p.get)).get
  let u := tabulate (Vault.select m (fun i => min (m i) (a i)))
  let p' := Vault.quotes t U u.get
  let z := Balance.sumGrid (pair p'.get w b.left b.right) b.main
  tabulate (Vault.select (fun i => min (m i) (z.get i)) u.get)

def loop (t c : Vec) (U : Cells) (b : ListBook)
    (w : Axis → Rat) : Nat → Index Rat
  | 0 => Vault.initial c
  | n+1 =>
    let m := loop t c U b w n
    let next := Balance.settle t U b w m.get
    tabulate fun i => Vault.round (next.get i)


def finish (b : ListBook) (w v : Axis → Rat) :=
  Balance.clear (pair v w b.left b.right) b.main

@[noinline] def accept (t c : Vec) (U : Cells) (b : ListBook)
    (w : Axis → Rat) (n : Nat) :=
  let m := loop t c U b w n
  finish b w (Vault.finalPrices U m.get).val

end N18.Radial.TinyNative.Delta.Meridian.Balance
