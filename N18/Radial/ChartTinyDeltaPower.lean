import N18.Radial.ChartTinyDeltaCull

namespace N18.Radial.TinyNative.Delta


def fixed : Nat := 1000000000000

def uniform : Values := create fun _ => 1

def heightPrice (v : Values) :=
  v.toArray.foldl (fun a r => r.toArray.foldl max a) (1/1000000000000)

def nextWeights (U : Cells) (w r : Values) : Values :=
  let g := contract U r
  let v := create fun i => 7*entry w i + 13*entry g i
  let m := heightPrice v
  create fun i => toQ (max 1000 (entry v i * scale / m).floor)

def refineWeights (U : Cells) (bs : List Block) : Nat → Values → Values
  | 0,w => w
  | n+1,w => refineWeights U bs n (nextWeights U w (charges bs w))

abbrev Map66 := Shelf (Shelf Nat)

def sum66 (f : Axis → Nat) :=
  ((List.finRange 22).map fun k => f (k,true,0)+f (k,true,1)+f (k,true,2)).sum

@[noinline] def powerTable (U : Cells) (w r : Values) : Map66 :=
  create fun i => create fun j =>
    (2 * U i j * entry r j * fixed / entry w i).floor.toNat

@[noinline] def apply66 (L : Map66) (x : Shelf Nat) :=
  create fun i =>
    let a := entry L i
    sum66 (fun j => entry a j * entry x j)

def step66 (L : Map66) (x : Shelf Nat) :=
  let y := apply66 L x
  let m := y.toArray.foldl (fun a r => r.toArray.foldl max a) 1
  create fun i => max 10 ((entry x i + 3*(entry y i * fixed / m))/4)

def iterate66 (L : Map66) : Nat → Shelf Nat → Shelf Nat
  | 0,x => x
  | n+1,x => iterate66 L n (step66 L x)

def perron (U : Cells) (w r : Values) : Values :=
  let L := powerTable U w r
  let p := iterate66 L 170 (create fun _ => fixed)
  create fun i => toQ (Int.ofNat (entry p i))

def schurTest (U : Cells) (w p r : Values) :=
  let b := contract U (create fun i => entry p i * entry r i)
  every fun i => decide (0 < entry w i ∧ 0 < entry p i ∧ 0 < entry r i ∧
    entry b i ≤ entry p i * entry w i)

def optimize (U : Cells) (bs : List Block) (m : Nat) (z : Values) :=
  let w := refineWeights U bs m z
  let r := charges bs w
  schurTest U w (perron U w r) r

end N18.Radial.TinyNative.Delta
