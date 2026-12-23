import N18.Radial.ChartFastCompile

namespace N18.Radial.Fast


structure Payment (n : Nat) where
  w : Weights
  m : Int
  share : Piece n
  rebate : Int

structure Pending (n : Nat) where
  booked : Sheet n
  spare : Int
  zero : Int
  errors : Int
  charges : List (Payment n)

namespace Pending
variable {n : Nat} (D : Pending n)

def empty (n : Nat) : Pending n := ⟨Sheet.zero n,0,0,0,[]⟩

def process (p : Sheet n) (a : Payment n) :=
  max (a.m*a.w.weight) (a.w.numerator a.share p + a.rebate*a.w.weight)

def due (p : Sheet n) :=
  D.charges.foldl (fun m a => m + process p a) 0

def total (p : Sheet n) := Totals.mk D.booked D.spare D.zero (D.due p) D.errors

def skeleton := Totals.mk D.booked D.spare D.zero 0 D.errors

def prices (M : Market) (q : Nat) := M.actual D.skeleton q

end Pending

variable {n : Nat} {r : Fin 13 → Nat} {c : Nat}

def Bid.applyTo (Q : Bid n) (D : Pending (n+1)) (z : Site) (m : Int) :=
  let w := z.w
  let a := Q.pay w
  let part := choose (w.price Q.prior) (m-a) w.weight
  let p := Payment.mk w m part a
  Pending.mk (D.booked.update w part) (D.spare+z.spare) (D.zero+z.zero)
    (D.errors+if 0 ≤ m then 0 else 1) (p::D.charges)

def Bid.record (Q : Bid n) (B : Pending (n+1)) (a : Four Site) (m : Four Int) :=
  allFour (fun z g => Q.applyTo z (at4 a g) (at4 m g)) B

def Bid.collect (Q : Bid n) (D : Board r c) (x : Field r c) :=
  Fin.foldl 13 (fun u i =>
    let h := D.table.get i
    let p := x.get i
    Fin.foldl (r i) (fun v j =>
      let s := (h.get j).sites
      let f := p.get j
      Fin.foldl c (fun w k => Q.record w (s.get k) (f.get k)) v) u)
    (Pending.empty (n+1))

end N18.Radial.Fast
