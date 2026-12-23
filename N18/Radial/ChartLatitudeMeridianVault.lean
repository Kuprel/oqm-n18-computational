import N18.Radial.ChartLatitudeMeridianJournal

namespace N18.Radial.TinyNative.Delta.Meridian
open Shifted Journal

namespace Vault

/-- Store the complete vector at each step so that a lookup only
reads the requested component. -/
@[noinline] def quotes (t : Vec) (U : Cells) (m : Axis → Rat) :=
  tabulate fun i =>
    min (offered t false m (U i) (Journal.best t false m (U i)))
        (offered t true m (U i) (Journal.best t true m (U i)))

def select (m n : Axis → Rat) (i : Axis) := if 9 ≤ i.1.val then n i else m i

def round (x : Rat) : Rat := ((-(-x * 1000000000000000).floor : Int):Rat)/1000000000000000

@[noinline] def settle (D : Key → Node) (t : Vec) (U : Cells) (b : Journal.Book)
    (w m : Axis → Rat) :=
  let p := Vault.quotes t U m
  let a := (Meter.tally b.aside (Meter.series p.get)).get
  let u := tabulate (Vault.select m (fun i => min (m i) (a i)))
  let p' := Vault.quotes t U u.get
  let z := sumGrid D p'.get w b.main
  tabulate (Vault.select (fun i => min (m i) (z.get i)) u.get)

def initial (c : Vec) :=
  let v := seed c
  tabulate fun i => 2 * entry v i

def loop (D : Key → Node) (t c : Vec) (U : Cells) (b : Journal.Book)
    (w : Axis → Rat) : Nat → Index Rat
  | 0 => Vault.initial c
  | n+1 =>
    let m := loop D t c U b w n
    let next := Vault.settle D t U b w m.get
    tabulate fun i => Vault.round (next.get i)

@[noinline] def finalPrices (U : Cells) (m : Axis → Rat) :=
  let v := tabulate fun i => TinyNative.sum fun j => U i j * m j
  TinyNative.Box.mk fun i : Axis => if decide (0 < i.1.val ∧ i.1.val < 9) then v.get i else 0

@[noinline] def accept (D : Key → Node) (t c : Vec) (U : Cells) (b : Journal.Book)
    (w : Axis → Rat) (n : Nat) :=
  let m := loop D t c U b w n
  Meridian.clear D (Vault.finalPrices U m.get).val w b.main

end Vault
end N18.Radial.TinyNative.Delta.Meridian
