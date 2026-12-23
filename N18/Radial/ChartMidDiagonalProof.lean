import N18.Radial.ChartMidDiagonal
import N18.Radial.ChartMidSqrtProof

namespace N18.Radial.Fast.ShortProduct.Diagonal

theorem pos_eq (x : Int64) : (pos x).toNat = x.toInt.toNat := by
  rw [pos]
  split
  · next h =>
    have a : 0 ≤ x.toInt := Int64.le_iff_toInt_le.mp h
    have e := abs_val x a
    omega
  · next h =>
    rw [Int64.le_iff_toInt_le] at h
    change ¬ 0 ≤ x.toInt at h
    change 0 = _
    omega

theorem part_eq (s : Bool) (x : Word) (h : Bolt.nearby x = true) :
    (part s x).toNat = (Charges.upper s x).toNat ∧ (part s x).toNat ≤ 281474976710656 := by
  obtain ⟨_,a,b,_⟩ := near_bounds ((Bolt.nearby_eq x).symm.trans h)
  have e := (light_neg (small_light a)).1
  simp only [Bolt.nearby,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
  rw [Small,abs_le] at a b
  cases s
  · rw [part,if_neg (by decide),pos_eq,e]
    have g : Charges.upper false x = -x.lo.toInt := by
      simp [Charges.upper,Word.a,Word.read,h.1.1.1]
    rw [g]
    exact ⟨rfl,by omega⟩
  · rw [part,if_pos rfl,pos_eq]
    have g : Charges.upper true x = x.hi.toInt := by
      simp [Charges.upper,Word.b,Word.read,h.1.1.1]
    rw [g]
    exact ⟨rfl,by omega⟩

theorem cost_eq (s : Bool) (d : Four Word) (h : narrow d = true) :
    (cost s d).toNat = Radical.cost s d := by
  simp only [narrow,Bool.and_eq_true] at h
  obtain ⟨a,b⟩ := part_eq s _ h.1.1
  obtain ⟨c,e⟩ := part_eq s _ h.1.2
  obtain ⟨f,g⟩ := part_eq s _ h.2.1
  obtain ⟨i,j⟩ := part_eq s _ h.2.2
  simp only [cost,Radical.cost,UInt64.toNat_div,UInt64.toNat_add,
    show (7:UInt64).toNat = 7 by rfl,show (8:UInt64).toNat = 8 by rfl]
  omega

theorem both_eq (x : Shortcuts.Tile) :
    both x = ⟨Radical.net true x,Radical.net false x⟩ := by
  rw [both]
  split
  · next h =>
    rw [cost_eq _ _ h,cost_eq _ _ h]
    rfl
  · rfl

theorem pair_eq : pair = Radical.pair := by
  funext x y
  simp only [pair,both_eq,Radical.pair]

end N18.Radial.Fast.ShortProduct.Diagonal
