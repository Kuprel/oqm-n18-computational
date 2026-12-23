import N18.Radial.ChartFirstShort
import N18.Radial.ChartFirstLockedProof

namespace N18.Radial.Fast.ShortProduct

def Small (x : Int64) := |x.toInt| ≤ 281474976710656

theorem small_light {x : Int64} (h : Small x) : Word.light x = true := by
  rw [Small,abs_le] at h
  rw [light_iff]
  omega

theorem headroom {x : Int64} (h : Small x) : (high (absWord x)).toNat ≤ 65536 := by
  have e := (magnitude (small_light h)).1
  rw [high_eq]
  unfold Small at h
  omega

theorem floor_ok {x y : Int64} (hx : Small x) (hy : Small y) :
    (floor x y).toInt = x.toInt*y.toInt / 2199023255552 ∧
      -9223372036854775808 < (floor x y).toInt := by
  have a := small_light hx
  have b := small_light hy
  have u := (magnitude a).2
  have v := (magnitude b).2
  have e : Short (absWord x) (absWord y) := by
    rw [Short,leading_eq _ _ u v]
    have k := Nat.mul_le_mul (headroom hx) (headroom hy)
    omega
  have p : ¬ ((549755813888:UInt64) ≤ leading (absWord x) (absWord y)) := by
    change ¬ 549755813888 ≤ (leading _ _).toNat
    exact Nat.not_le.mpr e
  have d : exactBit (absWord x) (absWord y) =
      (absWord x * absWord y % 2199023255552 == 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [(product_quotient _ _ u v e).2,beq_iff_eq,← UInt64.toNat_inj,Limb.remainder]
    rfl
  have f : floor x y = lower x y := by simp only [floor,lower,rounded,p,d,if_false]
  rw [f]
  exact lower_eq a b e

theorem select (a b c d : ℤ) (h : a ≤ b) (k : c ≤ d) :
    (if 0 ≤ a then
      if 0 ≤ c then a*c else b*c
    else if b ≤ 0 then
      if d ≤ 0 then b*d else a*d
    else if 0 ≤ c then a*d
    else if d ≤ 0 then b*c
    else min (a*d) (b*c)) =
      min (min (a*c) (a*d)) (min (b*c) (b*d)) := by
  split
  · rename_i ha
    have m := mul_le_mul_of_nonneg_left k ha
    have n := mul_le_mul_of_nonneg_left k (ha.trans h)
    split
    · rename_i hc
      have p := mul_le_mul_of_nonneg_right h hc
      omega
    · rename_i hc
      have p := mul_le_mul_of_nonpos_right h (le_of_not_ge hc)
      omega
  · rename_i ha
    have u := mul_le_mul_of_nonpos_left k (le_of_not_ge ha)
    split
    · rename_i hb
      have v := mul_le_mul_of_nonpos_left k hb
      split
      · rename_i hd
        have w := mul_le_mul_of_nonpos_right h hd
        omega
      · rename_i hd
        have w := mul_le_mul_of_nonneg_right h (le_of_not_ge hd)
        omega
    · rename_i hb
      have v := mul_le_mul_of_nonneg_left k (le_of_not_ge hb)
      split
      · rename_i hc
        have m := mul_le_mul_of_nonneg_right h hc
        omega
      · rename_i hc
        have m := mul_le_mul_of_nonpos_right h (le_of_not_ge hc)
        split
        · rename_i hd
          have w := mul_le_mul_of_nonpos_right h hd
          omega
        · omega

theorem minimum_eq {a b c d : Int64}
    (ha : Small a) (hb : Small b) (hc : Small c) (hd : Small d)
    (h : a.toInt ≤ b.toInt) (k : c.toInt ≤ d.toInt) :
    (minimum a b c d).toInt =
      min (min (a.toInt*c.toInt) (a.toInt*d.toInt))
        (min (b.toInt*c.toInt) (b.toInt*d.toInt)) / 2199023255552 ∧
      -9223372036854775808 < (minimum a b c d).toInt := by
  have p := floor_ok ha hc
  have q := floor_ok ha hd
  have r := floor_ok hb hc
  have s := floor_ok hb hd
  constructor
  · rw [← select _ _ _ _ h k]
    simp only [minimum,Int64.le_iff_toInt_le,show (0:Int64).toInt = 0 from rfl]
    split_ifs <;> simp only [Word.i64_min,p.1,q.1,r.1,s.1,Word.down_min]
  · unfold minimum
    split
    · split
      · exact p.2
      · exact r.2
    · split
      · split
        · exact s.2
        · exact q.2
      · split
        · exact q.2
        · split
          · exact r.2
          · rw [Word.i64_min]
            exact lt_min q.2 r.2

end N18.Radial.Fast.ShortProduct
