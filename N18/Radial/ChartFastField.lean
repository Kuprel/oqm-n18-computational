import N18.Radial.ChartFastBoard

namespace N18.Radial.Fast


abbrev Field (r : Fin 13 → Nat) (c : Nat) :=
  Family fun i => Cache (r i) (Cache c (Four Int))

structure Input where
  sweeps : Cache 13 Sweep
  sizes : Cache 13 Sizes

variable {r : Fin 13 → Nat} {c : Nat}

def Slice.line (v : Slice c) (b t : Word) : Line := ⟨b,t,v.z,v.l⟩

def costs (D : Board r c) (A : Input) (b t : Word) (top : Bool) : Field r c :=
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := f.row top ((l.get j).line b t) w
      cache fun k => row.actual (D.x.get k)

def allFour {A : Type} (step : A → Pair → A) (x : A) :=
  step (step (step (step x (true,true)) (true,false)) (false,true)) (false,false)

variable {n : Nat}

def Bid.cycle (Q : Bid n) (V : Sheet (n+1)) (B : Totals (n+1))
    (a : Four Site) (m : Four Int) :=
  allFour (fun z g => Q.step V z (at4 a g) (at4 m g)) B

def Bid.tally (Q : Bid n) (V : Sheet (n+1)) (D : Board r c) (x : Field r c) :=
  Fin.foldl 13 (fun u i =>
    let h := D.table.get i
    let p := x.get i
    Fin.foldl (r i) (fun v j =>
      let s := (h.get j).sites
      let f := p.get j
      Fin.foldl c (fun w k => Q.cycle V w (s.get k) (f.get k)) v) u)
    (Totals.empty (n+1))

end N18.Radial.Fast
