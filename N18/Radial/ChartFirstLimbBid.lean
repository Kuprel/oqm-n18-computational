import N18.Radial.ChartFirstLimb

namespace N18.Radial.Fast.Limb

/-- Pricing callbacks for both upper and lower packets. The endpoint values
are carried through binary search so the lower test can reuse them. -/
structure Bracket (n : Nat) where
  part : Piece n
  x : Int
  y : Int

variable {n : Nat}

def split (i j : Fin n) (x y m w : Int) : Bracket n :=
  let v := if x ≤ m ∧ m < y then up ((y-m)*w) (y-x) else w
  ⟨⟨i,j,max 0 (min v w)⟩,x,y⟩

def search (cost : Fin n → Int) (m w : Int) :
    Nat → Fin n → Fin n → Int → Int → Bracket n
  | 0,i,j,x,y => split i j x y m w
  | fuel+1,i,j,x,y =>
    if j.val ≤ i.val + 1 then split i j x y m w else
      let k : Fin n := ⟨(i.val+j.val)/2,by omega⟩
      let z := cost k
      if z ≤ m then search cost m w fuel k j z y else search cost m w fuel i k x z

def choose (cost : Fin (n+1) → Int) (m w : Int) : Bracket (n+1) :=
  let top := Fin.last n
  let y := cost top
  if y ≤ m then ⟨⟨top,top,w⟩,y,y⟩ else search cost m w 16 0 top (cost 0) y

def apply (Q : Bid n) (D : Pending (n+1)) (z : Site) (m : Int) :=
  let w := z.w
  let a := Q.pay w
  let s := (choose (price Q.prior w) (m-a) w.weight).part
  Pending.mk (update D.booked w s) (D.spare+z.spare) (D.zero+z.zero)
    (D.errors+if 0 ≤ m then 0 else 1) (⟨w,m,s,a⟩::D.charges)

def certify (Q : Bid n) (D : Totals (n+1)) (z : Site) (m : Int) :=
  let w := z.w
  let b := choose (price Q.prior w) (m-Q.pay w) w.weight
  let s := b.part
  let bill := b.x*s.amount + b.y*(w.weight-s.amount)
  Totals.mk (update D.booked w s) (D.spare+z.spare) (D.zero+z.zero) D.gross
    (D.errors+if bill ≤ m*w.weight then 0 else 1)

def charge (V : Sheet n) (p : Payment n) :=
  max (p.m*p.w.weight) (numerator p.w p.share V + p.rebate*p.w.weight)

def due (D : Pending n) (V : Sheet n) :=
  D.charges.foldl (fun m p => m + charge V p) 0

variable {r : Fin 13 → Nat} {k : Nat}

def walk {B : Type} (pay : B → Site → Int → B) (D : Board r k) (x : Field r k) (start : B) :=
  Fin.foldl 13 (fun u i =>
    let h := D.table.get i
    let p := x.get i
    Fin.foldl (r i) (fun v j =>
      let s := (h.get j).sites
      let f := p.get j
      Fin.foldl k (fun w t =>
        let a := s.get t
        let m := f.get t
        allFour (fun z g => pay z (at4 a g) (at4 m g)) w) v) u) start

def upper (Q : Bid n) (D : Board r k) (x : Field r k) :=
  walk (apply Q) D x (Pending.empty (n+1))

def lower (Q : Bid n) (D : Board r k) (x : Field r k) :=
  walk (certify Q) D x (Totals.empty (n+1))

end N18.Radial.Fast.Limb
