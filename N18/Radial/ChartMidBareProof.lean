import N18.Radial.ChartMidBare
import N18.Radial.ChartMidQuickProof

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Bare

variable {r c : Nat}

theorem restore_empty : restore (Ledger.empty 9) = Ledger.empty 9 := by
  simp [restore,Ledger.empty,Ledger.K]

theorem restore_absorb (A : Ledger 9) (G : Matrix9) (eps norm area d a : Int) (f : Bool) :
    restore (absorb A G eps norm area d a f) =
      Fuel.absorb (restore A) G eps norm area d a f := by
  by_cases h : a = 0
  · subst a
    cases f <;> simp [restore,absorb,Fuel.absorb,Ledger.K,mul_add,mul_assoc,mul_comm]
  · simp [restore,absorb,Fuel.absorb,Ledger.K,h,mul_add,mul_assoc,mul_comm,mul_left_comm]

theorem restore_record (A : Ledger 9) (V : Pool.Nets r c Pool.Point)
    (i : Fin r) (j : Fin c) (p : Packet) (R : Terms) (m : Int) :
    restore (record A V i j p R m) = Fuel.record (restore A) V i j p R m := by
  simp only [record,restore_absorb,Fuel.record]

theorem fold {n : Nat} (u v : Ledger 9 → Fin n → Ledger 9)
    (h : ∀ a j, restore (u a j) = v (restore a) j) :
    restore (Fin.foldl n u (Ledger.empty 9)) = Fin.foldl n v (Ledger.empty 9) := by
  induction n with
  | zero => exact restore_empty
  | succ n ih =>
    rw [Fin.foldl_succ_last,Fin.foldl_succ_last,h]
    exact congrArg (fun a => v a (Fin.last n))
      (ih (fun a j => u a j.castSucc) (fun a j => v a j.castSucc) (fun _ _ => h _ _))

theorem restore_sweep (C : Pool.Nets r c Pool.Point) (i : Fin r) (P : Cache c Packet)
    (T : Terms) (m : Fin c → Int) :
    restore (sweep C i P T m) = Fuel.sweep C i P T m :=
  fold _ _ (fun a j => restore_record a C i j (P.get j) T (m j))

theorem charge_eq (P : Pool.Group r c) (V : Pool.Nets r c (Cache 8 Int))
    (T : Terms) (m : Fin r → Fin c → Int) (e : Cache 9 (Fin 89)) :
    charge P V T m e = Quick.charge P V T m e := by
  simp only [charge,restore_sweep,Quick.charge]

end Bare

end N18.Radial.MidCalc
