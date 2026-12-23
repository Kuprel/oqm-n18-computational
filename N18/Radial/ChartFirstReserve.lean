import N18.Radial.ChartFirstWalk

namespace N18.Radial.Fast.Refine


structure Reserve where
  spare : Int
  zero : Int

def allowance {r : Fin 13 → Nat} {c : Nat} (D : Board r c) : Reserve :=
  Fin.foldl 13 (fun u i =>
    let a := D.table.get i
    Fin.foldl (r i) (fun v j =>
      let b := (a.get j).sites
      Fin.foldl c (fun w k =>
        let s := b.get k
        allFour (fun z g =>
          let t := at4 s g
          Reserve.mk (z.spare+t.spare) (z.zero+t.zero)) w) v) u) (Reserve.mk 0 0)

namespace Book
variable {n : Nat} (B : Book n) (R : Reserve) (M : Market) (q : Nat)

def balance : Totals n := ⟨B.table,R.spare,R.zero,0,0⟩

def prices := M.actual (B.balance R) q

def verify (accept : Int → Bool) :=
  let V := B.prices R M q
  V.passes V && accept (B.due V)

end Book

end N18.Radial.Fast.Refine
