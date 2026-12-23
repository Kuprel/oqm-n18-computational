import N18.Radial.ChartMidSqrt
import N18.Radial.ChartMidTrunkFieldProof

namespace N18.Radial.Fast.ShortProduct.Square

theorem square_ok (k : UInt64) : ((square k).toNat : ℤ) = Radical.square k.toNat := by
  change _ = ((square k.toNat.toUInt64).toNat:ℤ)
  rw [show k.toNat.toUInt64 = k by simp]

theorem accepted_ok {x k : UInt64} (h : accepted x k = true) :
    k.toNat < 140737488355327 ∧ Radical.checked ((x.toNat : ℤ)) = (k.toNat : ℤ) := by
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq,UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  change k.toNat < 140737488355327 at a
  have e : (k+1).toNat = k.toNat+1 := by
    rw [UInt64.toNat_add,show (1:UInt64).toNat = 1 by rfl]
    omega
  refine ⟨a,?_⟩
  rw [Radical.checked_eq]
  symm
  apply Radical.trial
  rw [← e,← square_ok,← square_ok]
  omega

theorem pack_ok {a b : UInt64} (ha : a.toNat < 140737488355327)
    (hb : b.toNat < 140737488355327) :
    Word.mk a.toInt64 (b+1).toInt64 none =
      Word.pack ((a.toNat : ℤ)) ((b.toNat : ℤ)+1) := by
  have e : (b+1).toNat = b.toNat+1 := by
    rw [UInt64.toNat_add,show (1:UInt64).toNat = 1 by rfl]
    omega
  have u : Word.fits ((a.toNat : ℤ)) = true := by
    simp only [Word.fits,Bool.and_eq_true,decide_eq_true_eq]
    omega
  have v : Word.fits ((b.toNat : ℤ) + 1) = true := by
    simp only [Word.fits,Bool.and_eq_true,decide_eq_true_eq]
    omega
  rw [Word.pack,u,v,Bool.and_self,if_pos rfl]
  have xa : a.toInt64 = Int64.ofInt (a.toNat:ℤ) := by
    apply Int64.toInt_inj.mp
    rw [int_of_u64 _ (by omega),Word.fits_ok u]
  have xb : (b+1).toInt64 = Int64.ofInt ((b.toNat:ℤ)+1) := by
    apply Int64.toInt_inj.mp
    rw [int_of_u64 _ (by omega),Word.fits_ok v,e]
    omega
  rw [xa,xb]

theorem normalized_eq (v : Word) :
    normalized v = Word.pack (Radical.checked (max 0 v.a)) (Radical.checked v.b + 1) := by
  rw [normalized]
  dsimp only
  split
  · next h =>
    split
    · next ok =>
      simp only [Bool.and_eq_true,decide_eq_true_eq,Int64.le_iff_toInt_le,
        show (0:UInt64).toInt64.toInt = 0 by rfl,Option.isNone_iff_eq_none] at h
      obtain ⟨⟨hv,lo⟩,hi⟩ := h
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨pa,ca⟩ := accepted_ok a
      obtain ⟨pb,cb⟩ := accepted_ok b
      have l : max 0 v.a = (v.lo.toUInt64.toNat : ℤ) := by
        simp only [Word.a,Word.read,hv,max_eq_right lo]
        exact (abs_val v.lo lo).symm
      have r : v.b = (v.hi.toUInt64.toNat : ℤ) := by
        simp only [Word.b,Word.read,hv]
        exact (abs_val v.hi hi).symm
      rw [l,r,ca,cb]
      exact pack_ok pa pb
    · rfl
  · rfl

theorem normal_eq (x : Word) : normal x = Radical.normal x := by
  rw [normal,normalized_eq]
  rfl

end N18.Radial.Fast.ShortProduct.Square
