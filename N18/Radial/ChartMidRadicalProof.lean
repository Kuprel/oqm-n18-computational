import N18.Radial.ChartMidRadical
import N18.Radial.ChartMidCastingProof
import N18.Radial.ChartFirstPackedProof

namespace N18.Radial.Fast.ShortProduct.Radical

theorem square_eq (k : ℕ) (h : k < 140737488355328) : square k = prodUp k k := by
  have g : PackedCost.fits k = true := by
    apply decide_eq_true
    omega
  rw [← PackedCost.times_eq]
  simp only [PackedCost.times,PackedCost.term,g,Bool.and_self,if_true,Limb.word,
    Int.toNat_natCast]
  rfl

theorem trial (x : ℤ) (k : ℕ) (h : 0 ≤ x ∧ k < 140737488355327 ∧
    square k ≤ x ∧ x < square (k+1)) : Int.ofNat k = ShortProduct.root x := by
  rw [square_eq k (by omega),square_eq (k+1) (by omega)] at h
  unfold prodUp up Word.unit at h
  have hs : k*k ≤ (x*Word.unit).toNat ∧ (x*Word.unit).toNat < (k+1)*(k+1) := by
    unfold Word.unit
    have ha := Int.natCast_mul k k
    have hb := Int.natCast_mul (k+1) (k+1)
    omega
  rw [ShortProduct.root_eq,Word.root,← checkRoot_eq _ k,checkRoot,if_pos hs]
  rfl

theorem checked_eq : checked = ShortProduct.root := by
  funext x
  dsimp only [checked]
  split
  · apply trial
    assumption
  · rfl

theorem normal_eq : normal = Fused.normal := by
  funext x
  simp only [normal,Fused.normal,checked_eq]

theorem symmetric_eq : symmetric = Word.sym := by
  funext x
  rw [symmetric]
  split
  · rename_i h
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
    have h₂ := (Bolt.light_eq x.hi).symm.trans h₁
    rw [Fast.light_iff] at h₂
    have hx : x.raw = none := Option.isNone_iff_eq_none.mp h₀
    have hb : x.b = x.hi.toInt := by simp [Word.b,Word.read,hx]
    have pos : Word.fits x.hi.toInt = true := by
      simp only [Word.fits,Bool.and_eq_true,decide_eq_true_eq]
      omega
    have neg : Word.fits (-x.hi.toInt) = true := by
      simp only [Word.fits,Bool.and_eq_true,decide_eq_true_eq]
      omega
    rw [Word.sym,hb,Word.pack,neg,pos]
    simp
  · rfl

theorem near_eq : near = Word.near := by
  funext x y
  rw [near,symmetric_eq]
  rfl

theorem closer_eq : closer = Word.closer := by
  funext x y
  rw [closer,symmetric_eq]
  rfl

theorem cost_eq (s : Bool) (d : Four Word) :
    Int.ofNat (cost s d) = up (sum4 fun i => max 0 (Charges.upper s (at4 d i))) 8 := by
  change ((cost s d : ℕ) : ℤ) = _
  simp only [cost,up,sum4,at4,Two.get,if_true,Bool.false_eq_true,if_false]
  omega

theorem net_eq : net = Shortcuts.net := by
  funext s x
  simp only [net,Shortcuts.net,cost_eq]

end N18.Radial.Fast.ShortProduct.Radical
