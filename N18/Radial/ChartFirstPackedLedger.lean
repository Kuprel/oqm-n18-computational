import N18.Radial.ChartFirstPackedProof

namespace N18.Radial.Fast.PackedCost

variable {n : ℕ}

theorem scatter_eq (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → ℤ) (m : ℤ) :
    scatter P k j v m = P.scatter k j (fun s => prodUp m (v s)) Fast.order := by
  simp only [scatter,times_eq]
  rfl

theorem deposit_eq (P : Sheet n) (k : Fin n) (w : Weights) (m : ℤ) :
    deposit P k w m = P.deposit k w m := by
  simp only [deposit,Sheet.deposit,scatter_eq]

theorem update_eq (P : Sheet n) (w : Weights) (s : Piece n) :
    update P w s = P.update w s := by
  simp only [update,Sheet.update,deposit_eq]

theorem numerator_eq (w : Weights) (s : Piece n) (V : Sheet n) :
    numerator w s V = w.numerator s V := by
  simp only [numerator,Weights.numerator,price_eq,beq_iff_eq]
  split_ifs <;> simp_all



open Refine

theorem assign_eq (P : Quick.Guide (n+1)) : assign P = FixedTilt.assign P := by
  funext B w m
  simp only [assign,FixedTilt.assign,update_eq,Limb.update_eq]

theorem cost_eq (V : Sheet n) : cost V = FixedTilt.cost V := by
  funext a
  simp only [cost,FixedTilt.cost,numerator_eq,Limb.numerator_eq]

theorem apply_eq (Q : Bid n) : PackedCost.apply Q = Limb.apply Q := by
  funext B z m
  simp only [PackedCost.apply,Limb.apply,price_eq,Limb.price_eq,update_eq,Limb.update_eq]

theorem charge_eq (V : Sheet n) : charge V = Limb.charge V := by
  funext a
  simp only [charge,Limb.charge,numerator_eq,Limb.numerator_eq]

theorem due_eq (D : Pending n) (V : Sheet n) : due D V = Limb.due D V := by
  simp only [due,Limb.due,charge_eq]

end N18.Radial.Fast.PackedCost
