import N18.Harmonic.Spline
import N18.Harmonic.Layout
import N18.Harmonic.SingleGrid

/-!
# Weights, normalization, and safety of the integer projection
-/
noncomputable section
namespace N18.Harmonic

def base (i : Ix) : ℝ := (width i : ℝ) / 8000

theorem base_sum : ∑ i, base i = 1 := by
  have h : ∑ i, width i = 8000 := by rw [← indices_sum]; decide +kernel
  unfold base
  rw [← sum_divide,← Nat.cast_sum,h]
  norm_num

theorem base_unit : pairing rho base = 1 := by
  have h : ∑ i, reserve i * width i = Q*8000 := by rw [← indices_sum]; decide +kernel
  unfold pairing rho base
  simp only [div_mul_div_comm,← sum_divide,← Nat.cast_mul,← Nat.cast_sum,h]
  norm_num [Q]

theorem base_matrix (l : Law) (s : Bool) :
    joint (coeff (l.mat s)) base base = (matMass l s:ℝ) / (U * 8000^2:ℝ) := by
  simp only [joint,coeff,base,matMass,indices_sum,Nat.cast_sum,Nat.cast_mul,sum_divide]
  refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
  ring

def dil (m : Bool) : ℝ := (dilNum m:ℝ)/10000

theorem dil_lower (m : Bool) : 1 ≤ dil m := by cases m <;> norm_num [dil,dilNum]

theorem dil_upper (m : Bool) : dilNum m ≤ 10001 := by cases m <;> decide

variable {l : Law} {m : Bool}

theorem law_mass (h : Law.check m l = true) :
    joint (l.full false) base base + joint (l.full true) base base = 1 := by
  simp only [Law.check,Bool.and_eq_true,decide_eq_true_eq] at h
  have he : ((matMass l false:ℝ)+matMass l true)*M + (U:ℝ)*8000^2*l.eps =
      (U:ℝ)*8000^2*M := by
    have H := congrArg Nat.cast (α:=ℕ) (β:=ℝ) h.1.2.2.2.2.2
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using H
  simp only [Law.full,Bool.false_eq_true,↓reduceIte,joint_augmented,base_matrix,base_unit,prob]
  have hm : 0 < (M:ℝ) := by norm_num [M]
  have hu := u_pos
  field_simp
  linarith only [he]

theorem law_empty (h : Law.check m l = true) {i : Ix} (hi : reserve i = 0)
    (s : Bool) (j : Ix) : l.full s i j = 0 := by
  have a := indices_all (Bool.and_eq_true _ _ |>.mp h).2 i
  simp only [hi,bne_self_eq_false,Bool.false_or] at a
  have b := indices_all a j
  simp only [Bool.and_eq_true,beq_iff_eq] at b
  cases s <;> simp [Law.full,coeff,augmented,b.1,b.2,rho,hi]

theorem Lat.normal_of {p : Lat} (h : p.check = true) :
    p.Normal ∧ tent p.Z = p.hat := by
  simp only [Lat.check,decide_eq_true_eq] at h
  exact Lat.on_segment h.1 h.2.1

theorem safe_beam (hl : Law.check m l = true) {p : Lat} (hp : p.check = true)
    {d : Dir} (hd : d.check = true) : (beam l d.pt p).Valid := by
  simp only [Law.check,Lat.check,Dir.check,decide_eq_true_eq,Bool.and_eq_true] at hl hp hd
  have hc := hl.1.1
  have hs := hl.1.2.1
  have hs' := hl.1.2.2.1
  have hw := hl.1.2.2.2.1.le.trans (dil_upper m)
  obtain ⟨_,_,ht,hh⟩ := hd
  obtain ⟨_,_,hz,hy,hy',_⟩ := hp
  unfold Beam.Valid beam
  refine ⟨?_,?_,?_,?_⟩
  · exact (Nat.div_le_div_right (Nat.mul_le_mul_right H (Nat.mul_le_mul hz ht))).trans
      (by decide)
  · exact (Nat.div_le_div_right (Nat.mul_le_mul_right H (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul hy' hh) hs') hw))).trans (by decide)
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right H (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ hy) hs)))
  · exact (Nat.div_le_div_right (Nat.mul_le_mul_right H (Nat.mul_le_mul hz hc))).trans
      (by decide)

#print axioms law_mass
end N18.Harmonic
