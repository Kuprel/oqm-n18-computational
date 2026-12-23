import N18.Radial.ChartMidBracket
import N18.Radial.ChartMidPlankProof

namespace N18.Radial.Fast.Refine.Latitude.Bracket

def Good (p : Approx) (n : ℕ) (z : ℤ) :=
  p.main.toNat ≤ n*1152921504606846976 ∧
  p.err.toNat ≤ n*2147483648 ∧
  (p.main.toNat:ℤ)*17179869184 ≤ z ∧
  z ≤ ((p.main.toNat:ℤ)+p.err.toNat)*17179869184

theorem unit_bounds (x y : ℤ) (h : PackedCost.fits x = true)
    (k : PackedCost.fits y = true) :
    Good (term (Limb.word x) (Limb.word y)) 1 (x*y) := by
  obtain ⟨ex,_,bx,_⟩ := PackedCost.bounded h
  obtain ⟨ey,_,by',_⟩ := PackedCost.bounded k
  let a := high (Limb.word x)
  let b := high (Limb.word y)
  have ha : a.toNat = (Limb.word x).toNat / 131072 := UInt64.toNat_div _ _
  have hb : b.toNat = (Limb.word y).toNat / 131072 := UInt64.toNat_div _ _
  have u : a.toNat ≤ 1073741823 := by omega
  have v : b.toNat ≤ 1073741823 := by omega
  have w := Nat.mul_le_mul u v
  have l : ((a.toNat:ℤ)*131072)*(b.toNat*131072) ≤ x*y :=
    mul_le_mul (by omega) (by omega) (by positivity) (by omega)
  have r : x*y ≤ ((a.toNat+1:ℤ)*131072)*((b.toNat+1)*131072) :=
    mul_le_mul (by omega) (by omega) (by omega) (by positivity)
  rw [show ((a.toNat:ℤ)*131072)*(b.toNat*131072) =
      ((a.toNat*b.toNat:ℕ):ℤ)*17179869184 by push_cast; ring] at l
  rw [show ((a.toNat+1:ℤ)*131072)*((b.toNat+1)*131072) =
      (((a.toNat*b.toNat:ℕ):ℤ)+a.toNat+b.toNat+1)*17179869184 by push_cast; ring] at r
  change Good ⟨a*b,a+b+1⟩ _ _
  simp only [Good,UInt64.toNat_mul,UInt64.toNat_add,show (1:UInt64).toNat = 1 by rfl]
  omega

theorem join {p q : Approx} {m n : ℕ} {x y : ℤ} (a : Good p m x) (b : Good q n y)
    (cap : m+n ≤ 12) : Good (add p q) (m+n) (x+y) := by
  simp only [Good,add,UInt64.toNat_add] at *
  omega

theorem test_exact {p : Approx} {m z : ℤ} (h : Good p 12 z)
    (q : PackedCost.fits m = true) :
    test p (Limb.word m * 128) (fun _ => decide (up z Word.unit ≤ m)) =
      decide (up z Word.unit ≤ m) := by
  obtain ⟨e,_,b,_⟩ := PackedCost.bounded q
  unfold Good at h
  rw [test]
  split
  · next bad =>
    rw [UInt64.lt_iff_toNat_lt,UInt64.toNat_mul,show (128:UInt64).toNat = 128 by rfl] at bad
    symm
    apply decide_eq_false
    change ¬ -((-z)/2199023255552) ≤ m
    omega
  · split
    · next pass =>
      rw [UInt64.le_iff_toNat_le,UInt64.toNat_add,UInt64.toNat_mul,show (128:UInt64).toNat = 128 by rfl] at pass
      symm
      apply decide_eq_true
      change -((-z)/2199023255552) ≤ m
      omega
    · rfl

end N18.Radial.Fast.Refine.Latitude.Bracket
