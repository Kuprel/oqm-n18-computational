import N18.Radial.ChartMidMeterDue
import N18.Radial.ChartMidMeterProof
import N18.Radial.ChartMidStampProof

namespace N18.Radial.Fast.PriceRows.Meter

open Clerk (Account Item)
open PackedCost (term merge term_ok merge_ok)
variable {r : Fin 13 → ℕ} {k n : ℕ}

set_option maxRecDepth 4096 in
theorem append_products (z : Total) (x y a b m w s t : ℤ) :
    (append z (term m w) (merge (merge (term x a) (term y b)) (term s t))
      (fun _ => max (m*w) (x*a+y*b+s*t))).value =
    z.value + max (m*w) (x*a+y*b+s*t) := by
  have g := merge_ok (merge_ok (term_ok x a) (term_ok y b) (by decide)) (term_ok s t) (by decide)
  exact append_ok z _ _ (m*w) (x*a+y*b+s*t) (term_ok m w) g
    (fun _ => max (m*w) (x*a+y*b+s*t)) rfl

theorem extend_eq (P : Table n) (z : Total) (p : Item n) :
    (extend P z p).value = z.value + Clerk.bill P p := by
  simp only [extend,append_products]
  simp only [Clerk.bill,ite_mul,zero_mul]

theorem fold_eq (P : Table n) (ps : List (Item n)) (z : Total) :
    (ps.foldl (extend P) z).value =
      ps.foldl (fun t p => t + Clerk.bill P p) z.value := by
  induction ps generalizing z with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons,List.foldl_cons,ih,extend_eq]

theorem due_eq (D : Account n) (V : Sheet n) : due D V = Clerk.due D V := by
  rw [due,fold_eq]
  rfl

theorem settle_eq (D : Board r k) (X : Field r k) (M : Market) (q : ℕ)
    (z : Word) (P : Sheet (n+1)) (fits : ℤ → Bool) :
    settle (Clerk.prepare D) X M q z P fits = Rapid.settle D X M q z P fits := by
  simp only [settle,← Stamp.settle_eq,Stamp.settle,due_eq]

end N18.Radial.Fast.PriceRows.Meter
