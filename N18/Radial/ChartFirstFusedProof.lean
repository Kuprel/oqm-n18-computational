import N18.Radial.ChartFirstFused
import N18.Radial.ChartFirstBoltFieldProof

namespace N18.Radial.Fast.ShortProduct.Fused

theorem addPair_eq (a : Word) (l h : Int64) :
    addPair a l h = a.sumB ⟨l,h,none⟩ := by
  simp only [addPair,Word.sumB,Bolt.usable,Option.isNone_none,Bool.true_and]
  rfl

theorem acc_eq (a x y : Word) : acc a x y = a.sumB (Bolt.mul x y) := by
  simp only [acc,Bolt.mul,addPair_eq]
  split <;> rfl

theorem descend_eq (x : Word) (h : fixed x = true) (p : List Word) :
    descend x p = Bolt.eval x p := by
  simp only [fixed,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨u,v⟩,w⟩,k⟩ := h
  have hw : ¬(0:UInt64).toInt64 ≤ -x.hi := fun e =>
    Int.not_le.mpr (Int64.lt_iff_toInt_lt.mp w) (Int64.le_iff_toInt_le.mp e)
  induction p with
  | nil => rfl
  | cons a ps ih =>
    simp only [descend,Bolt.eval,ih,Bolt.mul,u,Bool.true_and,addPair_eq]
    split
    · simp only [Bolt.minimum,v,k,hw,if_true,if_false]
      split_ifs <;> rfl
    · rfl

theorem eval_eq (x : Word) (p : List Word) : eval x p = Bolt.eval x p := by
  unfold eval
  split
  · exact descend_eq x (by assumption) p
  · rfl

theorem twice_eq (x : Word) : twice x = x.two := by
  simp only [twice,Bolt.usable_eq]
  split
  · next e => rw [Word.two,if_pos e]
  · rfl

theorem shift_eq (x : Word) : shift x = x.sub Word.one := by
  simp only [shift,Bolt.usable_eq]
  split
  · next e =>
    have h : Word.one.opp.usable = true := by decide
    rw [Word.sub,Word.add,e,h,Bool.and_self,if_pos rfl]
    rfl
  · rfl

theorem full_eq : full = Word.spans := by rfl
theorem left_eq : left = Word.goesLeft := by rfl
theorem right_eq : right = Word.goesRight := by rfl

theorem path_eq (n : ℕ) : path n = Fast.path n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [path,Fast.path,full_eq,twice_eq,left_eq,right_eq,shift_eq,ih]

theorem scan_eq : scan = Fast.scan := by
  funext x
  simp only [scan,Fast.scan,path_eq,Word.oppB_eq]

end N18.Radial.Fast.ShortProduct.Fused
