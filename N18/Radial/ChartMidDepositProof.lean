import N18.Radial.ChartMidDeposit
import N18.Radial.ChartMidRayBatch

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Deposit
open N18.Interpolation.LabelLaw.Ball.Chart.Mid.Book (scatter_kernel scatter_vector)
variable {n k : ℕ} {α : Type}

theorem cache_ext {v w : Cache n α} (h : ∀ i, v.get i = w.get i) : v = w := by
  cases v with
  | mk v hv =>
  cases w with
  | mk w hw =>
  have e : v = w := Array.ext (hv.trans hw.symm) fun i hi _ =>
    h ⟨i,by rwa [← hv]⟩
  cases e
  rfl

theorem get_alter (v : Cache n α) (i j : Fin n) (f : α → α) :
    (alter v i f).get j = if i = j then f (v.get j) else v.get j := by
  simp only [alter,Cache.get,Array.getElem_modify,Fin.ext_iff]

theorem read_sum (get : α → ℤ) (u : α → Fin k → α) (v : Fin k → ℤ) (z : α)
    (h : ∀ a i, get (u a i) = get a + v i) :
    get (Fin.foldl k u z) = get z + sumI v := by
  unfold sumI
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last,Fin.foldl_succ_last,h]
    rw [ih (fun a j => u a j.castSucc) (fun j => v j.castSucc) (fun _ _ => h _ _),add_assoc]

theorem get_push (e : Cache k (Fin n)) (v : Cache k ℤ) (w : Cache n ℤ) (p : Fin n) :
    (push e v w).get p = w.get p + Ledger.collapse e.get p v.get := by
  unfold push Ledger.collapse
  apply read_sum (fun a : Cache n ℤ => a.get p)
  intro a i
  rw [get_alter]
  split <;> simp

theorem get_block (e : Cache k (Fin n)) (M : Cache k (Cache k ℤ))
    (N : Cache n (Cache n ℤ)) (p q : Fin n) :
    ((block e M N).get p).get q =
      (N.get p).get q + Ledger.collapse e.get p (fun i =>
        Ledger.collapse e.get q (M.get i).get) := by
  unfold block
  rw [Ledger.collapse]
  apply read_sum (fun a : Cache n (Cache n ℤ) => (a.get p).get q)
  intro a i
  rw [get_alter]
  split <;> simp [get_push]

theorem add_eq (A : Ledger n) (e : Cache k (Fin n)) (B : Ledger k) :
    add A e B = A.add (Ledger.scatter e.get B) := by
  simp only [add,Ledger.add,Ledger.mk.injEq]
  refine ⟨cache_ext fun i => cache_ext fun j => ?_,cache_ext fun i => ?_,rfl⟩
  · simp only [cache_ok,get_block,scatter_kernel]
    rfl
  · simp only [cache_ok,get_push,scatter_vector]

theorem charge_eq {r c : Nat} (A : Ledger 89) (P : Pool.Group r c)
    (V : Pool.Nets r c (Cache 8 Int)) (T : Terms)
    (m : Fin r → Fin c → Int) (e : Cache 9 (Fin 89)) :
    charge A P V T m e = A.add (Bare.charge P V T m e) := by
  simp only [charge,add_eq,Bare.charge]

end Deposit

end N18.Radial.MidCalc
