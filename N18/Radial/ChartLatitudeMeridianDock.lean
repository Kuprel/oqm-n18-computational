import N18.Radial.ChartLatitudeMeridianVault

namespace N18.Radial.TinyNative.Delta.Meridian
open Shifted Journal Quick

namespace Dock

def coverMass (A : Sector) (x : Rat) :=
  let v := max 0 (rat A.arc.span.b) * max 0 (rat A.scale.b)
  (max A.band.low x - A.band.low) * v

def reduced (A : Sector) (x : Rat) :=
  let m := gains A x
  let y := coverMass A x
  Vector.ofFn fun j => min (m.get j) (shape A.band.P.e.weights j * y)

def add (D : Key → Node) (p w : Axis → Rat) (v : Meter.Grid) (A : Sector) :=
  let x := spanAt D p w A
  if x ≤ A.band.low then v else Meridian.collect v A.band.P (reduced A x)

@[noinline] def sumGrid (D : Key → Node) (p w : Axis → Rat) (zs : List Sector) :=
  let v := zs.foldl (Dock.add D p w) (Index.mk empty empty)
  tabulate fun i => rat (v.get i)

@[noinline] def settle (D : Key → Node) (t : Vec) (U : Cells) (b : Journal.Book)
    (w m : Axis → Rat) :=
  let p := Vault.quotes t U m
  let a := (Meter.tally b.aside (Meter.series p.get)).get
  let u := tabulate (Vault.select m (fun i => min (m i) (a i)))
  let p' := Vault.quotes t U u.get
  let z := Dock.sumGrid D p'.get w b.main
  tabulate (Vault.select (fun i => min (m i) (z.get i)) u.get)

def initial (c : Vec) :=
  let v := seed c
  tabulate fun i => 2 * entry v i

def loop (D : Key → Node) (t c : Vec) (U : Cells) (b : Journal.Book)
    (w : Axis → Rat) : Nat → Index Rat
  | 0 => Vault.initial c
  | n+1 =>
    let m := loop D t c U b w n
    let next := Dock.settle D t U b w m.get
    tabulate fun i => Vault.round (next.get i)

@[noinline] def finalPrices (U : Cells) (m : Axis → Rat) :=
  let v := tabulate fun i => TinyNative.sum fun j => U i j * m j
  TinyNative.Box.mk fun i : Axis => if decide (0 < i.1.val ∧ i.1.val < 9) then v.get i else 0

@[noinline] def accept (D : Key → Node) (t c : Vec) (U : Cells) (b : Journal.Book)
    (w : Axis → Rat) (n : Nat) :=
  let m := loop D t c U b w n
  Meridian.clear D (Vault.finalPrices U m.get).val w b.main

end Dock
end N18.Radial.TinyNative.Delta.Meridian
