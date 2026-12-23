import N18.Radial.ChartMidClerkCash

namespace N18.Radial.Fast.PriceRows.Clerk

variable {r : Fin 13 → Nat} {k n : Nat}

abbrev Register (r : Fin 13 → Nat) (k : Nat) :=
  Family (fun i => Cache (r i) (Cache k (Four Cell)))

/-- All tilts of the same board share the site data and its two
packed rows. Only the signed field and the prior prices change. -/
@[noinline] def prepare (D : Board r k) : Register r k :=
  keep fun i =>
    let t := D.table.get i
    cache fun j =>
      let s := (t.get j).sites
      cache fun k =>
        let a := s.get k
        ⟨⟨cell a.t.t,cell a.t.f⟩,⟨cell a.f.t,cell a.f.f⟩⟩

def walk (Q : Bid n) (P : Table (n+1)) (D : Register r k) (X : Field r k)
    (start : Account (n+1)) :=
  Fin.foldl 13 (fun u i =>
    let h := D.get i
    let p := X.get i
    Fin.foldl (r i) (fun v j =>
      let s := h.get j
      let f := p.get j
      Fin.foldl k (fun w t =>
        let a := s.get t
        let m := f.get t
        allFour (fun z g => enter Q P z (at4 a g) (at4 m g)) w) v) u) start

@[noinline] def upper (Q : Bid n) (D : Register r k) (X : Field r k) :=
  walk Q (table Q.prior) D X (blank (n+1))

def settle (D : Register r k) (X : Field r k) (M : Market) (q : Nat)
    (z : Word) (P : Sheet (n+1)) (fits : Int → Bool) :=
  let B := upper ⟨P,z,true⟩ D X
  let V := Tiers.actual M B.totals q
  decide (B.errors = 0) && fits (due B V) && V.passes V

end N18.Radial.Fast.PriceRows.Clerk
