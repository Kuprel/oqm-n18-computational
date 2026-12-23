import N18.Radial.ChartMidStores

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


namespace Limb

variable {x y : Int64} {a b : ℤ}

theorem high_bound (p : small x) (q : small y) :
    (high57 (absWord x) (absWord y)).toNat < 9223372036854775808 := by
  have ⟨u,v⟩ := abs_ok p
  have ⟨w,z⟩ := abs_ok q
  rw [high57_eq (by omega) (by omega),u,w]
  have t := Nat.mul_le_mul v.le z.le
  omega

theorem times_eq (p : small x) (q : small y) :
    (times x y).toInt = product x.toInt y.toInt := by
  have ⟨u,v⟩ := abs_ok p
  have ⟨w,z⟩ := abs_ok q
  have b := int_of_u64 _ (high_bound p q)
  have c : (high57 (absWord x) (absWord y)).toNat =
      (high57 x.toInt.natAbs.toUInt64 y.toInt.natAbs.toUInt64).toNat := by
    rw [high57_eq (by omega) (by omega),nat_product v z,u,w]
  simp only [times,p,q,Bool.and_self,if_true,product,v,z,and_self]
  simp only [below_zero]
  split
  · rw [b,c,Int.ofNat_eq_natCast]
  · rw [neg_eq _ (by rw [b];omega),b,c,Int.ofNat_eq_natCast]

theorem Stores.times (e : Stores x a) (f : Stores y b) :
    Stores (Limb.times x y) (product a b) := by
  intro h
  by_cases t : small x && small y
  · obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp t
    rw [← e p,← f q]
    exact times_eq p q
  · rw [Limb.times,if_neg t] at h
    exact False.elim ((show small failed ≠ true by decide) h)

end Limb

end
end N18.Radial.MidCalc
