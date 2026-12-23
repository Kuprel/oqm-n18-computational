import N18.Majority.Habitat

/-! # Refinement of a northern price segment -/
noncomputable section
namespace N18.Majority
open Harmonic (U H u_pos h_pos coord Mix)
open Fence (L R Seg index ax ay)
variable {j : Seg} {p : North} {z : ℝ}

theorem fit_bounds (h : fitted j p = true) :
    coord (L j) ≤ northY p ∧ northY p ≤ coord (R j) := by
  simp only [fitted,Bool.and_eq_true,decide_eq_true_eq] at h
  have l := Nat.cast_le (α:=ℝ) |>.mpr h.1.1
  have r := Nat.cast_le (α:=ℝ) |>.mpr h.1.2
  push_cast at l r
  have := u_pos
  unfold northY Band.Z coord
  constructor <;> field_simp <;> linarith only [l,r]

theorem fit_hat (h : fitted j p = true) (hp : p.h.good = true) (i : Pos) :
    p.h.hat i * ((R j:ℝ)-L j) =
      (if i = index j.castSucc then (R j:ℝ) - U*northY p else 0) +
      (if i = index j.succ then U*northY p - (L j:ℝ) else 0) := by
  simp only [fitted,Bool.and_eq_true,decide_eq_true_eq] at h
  have v := Nat.cast_inj (R:=ℝ) |>.mpr (of_decide_eq_true
    (List.all_eq_true.mp h.2 i (List.mem_finRange _)))
  have a := Nat.mul_le_mul_left 3 (Fence.seg_strict j).le
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub a,Nat.cast_sub h.1.1,Nat.cast_sub h.1.2,
    Nat.cast_ite,Nat.cast_ofNat,Nat.cast_zero] at v
  have k : 0 < (p.h.span:ℝ) := Nat.cast_pos.mpr (Hat.good_span hp)
  have e : (U:ℝ)*northY p = (p.b.z:ℝ)/3 := by
    have := u_pos
    unfold northY Band.Z
    field_simp
  rw [← p.h.part_real,e]
  field_simp
  split_ifs at v ⊢ <;> linarith only [v]

def evalMark (w : Quote) (p : North) (x : ℝ) :=
  p.h.atPoint fun i => fiber (mark w) i (ax x) (ay x)

theorem fitted_price (h : fitted j p = true) (hp : p.h.good = true) (w : Quote) (x : ℝ) :
    evalMark w p x = Fence.price j w (northY p) x := by
  have e : (0:ℝ) < R j - (L j:ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (Fence.seg_strict j))
  unfold evalMark Hat.atPoint
  rw [← show ∑ i, fiber (mark w) i (ax x) (ay x) * p.h.hat i = _ from p.h.hat_eval _]
  rw [Fence.price,eq_div_iff (mul_pos e h_pos).ne',← mul_assoc,Finset.sum_mul]
  simp only [mul_assoc,fit_hat h hp,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,mark_fiber]
  unfold Fence.column
  have := h_pos
  field_simp

theorem mark_at_height {b : Budget} {g : Spec} (a : Routes b g) (hz : 0 ≤ z) (hu : z < 1) :
    ∃ j, coord (L j) ≤ z ∧ z ≤ coord (R j) ∧
      ∀ w x, atHeight (windowsN g) northY z (fun p => evalMark w p x) =
        Fence.price j w z x := by
  let u := a.north.segment hz hu
  obtain ⟨j,_,h⟩ := List.any_eq_true.mp u.link.2
  rw [Bool.and_eq_true] at h
  have left := north_good a.weights _ (List.mem_map.mpr ⟨_,u.left,rfl⟩)
  have right := north_good a.weights _ (List.mem_map.mpr ⟨_,u.right,rfl⟩)
  refine ⟨j,(fit_bounds h.1).1.trans u.lo,u.hi.le.trans (fit_bounds h.2).2,fun w x => ?_⟩
  unfold windowsN
  rw [u.eval,fitted_price h.1 left,fitted_price h.2 right]
  unfold Fence.price
  conv_rhs => rw [← u.blend,Fence.column_mix]
  rw [div_eq_mul_inv,div_eq_mul_inv,u.u.mul,div_eq_mul_inv]

#print axioms mark_at_height
end N18.Majority
