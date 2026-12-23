import N18.Radial.ChartMidFuel
import N18.Radial.ChartMidDirectProof

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Fuel

theorem cache_self {n : Nat} {α : Type} (a : Cache n α) :
    cache a.get = a := by
  cases a with
  | mk d h =>
    subst n
    simp [cache]
    exact Array.ofFn_getElem

theorem absorb_eq (A : Ledger 9) (G : Matrix9) (eps norm area d a : Int) (f : Bool) :
    absorb A G eps norm area d a f =
      A.add (Ledger.integrate G eps norm area d a f) := by
  by_cases h : a = 0
  · subst a
    cases f <;> simp [absorb,Ledger.integrate,Ledger.add,Ledger.lin,Ledger.K,mag,cache_self]
  · simp [absorb,h,Ledger.add,Ledger.integrate,Ledger.K]

variable {r c : Nat}

theorem record_eq (A : Ledger 9) (V : Pool.Nets r c Pool.Point) (i : Fin r) (j : Fin c)
    (p : Packet) (R : Terms) (m : Int) :
    record A V i j p R m = A.add (Pool.put V i j p R m) := by
  simp only [record,absorb_eq,Pool.put,Pool.price]

theorem sweep_eq (C : Pool.Nets r c Pool.Point) (i : Fin r) (P : Cache c Packet)
    (T : Terms) (m : Fin c → Int) :
    sweep C i P T m = Pool.accumulate (fun j => Pool.put C i j (P.get j) T (m j)) := by
  simp only [sweep,record_eq,Pool.accumulate]

theorem invoice_eq (P : Pool.Group r c) (V : Pool.Nets r c (Cache 8 Int)) (T : Terms)
    (m : Fin r → Fin c → Int) (e : Fin 9 → Fin 89) :
    invoice P V T m (cache e) = Pool.invoice P V T m e := by
  have h : (cache e).get = e := funext (cache_ok e)
  simp only [invoice,sweep_eq,h,Pool.invoice]

end Fuel

end N18.Radial.MidCalc
