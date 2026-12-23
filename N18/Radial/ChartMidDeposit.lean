import N18.Radial.ChartMidRay

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Deposit

variable {n k : Nat}

/-- Accumulate a small indexed block by adding each of its entries in place.
Repeated indices combine by ordinary addition. -/
@[inline] def alter {α : Type} (v : Cache n α) (i : Fin n) (f : α → α) : Cache n α :=
  ⟨v.data.modify i.val f,by rw [Array.size_modify,v.size]⟩

def push (e : Cache k (Fin n)) (v : Cache k Int) (w : Cache n Int) :=
  Fin.foldl k (fun a i => alter a (e.get i) (fun x => x+v.get i)) w

def block (e : Cache k (Fin n)) (M : Cache k (Cache k Int)) (N : Cache n (Cache n Int)) :=
  Fin.foldl k (fun a i => alter a (e.get i) (push e (M.get i))) N

def add (A : Ledger n) (e : Cache k (Fin n)) (B : Ledger k) : Ledger n :=
  ⟨block e B.mat A.mat,push e B.vec A.vec,A.base+B.base⟩

def charge {r c : Nat} (A : Ledger 89) (P : Pool.Group r c)
    (V : Pool.Nets r c (Cache 8 Int)) (T : Terms)
    (m : Fin r → Fin c → Int) (e : Cache 9 (Fin 89)) :=
  let a := Quick.sweep T.rows V
  let h := Pool.accumulate fun j => Bare.restore (Bare.sweep a j (P.get j) T (m j))
  add A e h

end Deposit

end N18.Radial.MidCalc
