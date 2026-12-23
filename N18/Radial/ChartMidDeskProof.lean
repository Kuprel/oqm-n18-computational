import N18.Radial.ChartMidDesk
import N18.Radial.ChartLatitudeQueue

namespace N18.Radial.Fast.Refine.Latitude.Desk

open Express

variable {n : ℕ}

theorem equal {x y : Sheet n} (h : x.data = y.data) : x = y := by
  cases x; cases y; congr

theorem put_eq (P : Sheet n) (k : Fin n) (j : Fin 22) (b : Fin 6) (x : ℤ) :
    put P k j b x = Dense.increment P k j b x := by
  apply equal
  apply Array.ext
  · simp [put,Dense.increment]
  · intro i h₁ h₂
    simp only [put,Dense.increment,Array.getElem_set,Array.getElem_modify]
    split
    · subst i
      rfl
    · rfl

theorem put_zero (P : Sheet n) (k : Fin n) (j : Fin 22) (b : Fin 6) :
    Dense.increment P k j b 0 = P := by
  apply equal
  apply Array.ext
  · simp [Dense.increment]
  · intro i h₁ h₂
    simp [Dense.increment,Array.getElem_modify]

theorem bump_eq (P : Sheet n) (k : Fin n) (j : Fin 22) (b : Fin 6) (m x : UInt64) :
    bump P k j b m x = Dense.increment P k j b (Posting.product m x) := by
  rw [bump]
  split
  · rename_i e
    rw [beq_iff_eq] at e
    subst x
    have z : Posting.product m 0 = 0 := by
      simp [Posting.product,PackedCost.finish,quotient,leading,middle,high,low,trailing,PriceRows.rem]
    rw [z,put_zero]
  · exact put_eq _ _ _ _ _

theorem scatter_eq : scatter (n:=n) = Posting.scatter := by
  funext P k j v m
  simp only [scatter,Posting.scatter,bump_eq]

theorem deposit_eq : deposit (n:=n) = Posting.deposit := by
  funext P k w a b
  simp only [deposit,Posting.deposit,packed,scatter_eq]

theorem enter_eq : enter = Express.enter := by
  funext D e
  simp only [enter,Express.enter,deposit_eq]

theorem issue_eq : issue (n:=n) = Express.issue := by
  funext v S e
  simp only [issue,Express.issue,deposit_eq]

theorem move_eq : move = Solve.remove := by
  funext v s e
  simp only [move,Solve.remove,deposit_eq]

end N18.Radial.Fast.Refine.Latitude.Desk
