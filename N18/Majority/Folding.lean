import N18.Majority.Cosines
import Mathlib.Algebra.BigOperators.Intervals

/-! # Converting weighted rows to averages over the full circle -/
noncomputable section
namespace N18.Majority

theorem total_indices {α : Type} (f : ℕ → α) (g : α → ℝ) (n : ℕ) :
    Harmonic.total ((List.range n).map f) g = ∑ k ∈ Finset.range n, g (f k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih,List.range_succ]
    simp [Harmonic.total]

namespace Wheel
open Mean Finset
variable {m : ℕ} [NeZero m]

theorem val_sum (f : CircleIx m → ℝ) :
    ∑ i, f i = ∑ k ∈ range (4*m), f (k:CircleIx m) := by
  refine Finset.sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective _ h) ?_ (fun i _ => by rw [ZMod.natCast_zmod_val])
  intro k hk
  exact ⟨(k:CircleIx m),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hk)⟩

theorem half_sum {f : CircleIx m → ℝ} (he : ∀ i, f (refl i) = f i) :
    ∑ i, f i = 2*∑ k ∈ range (2*m), f (k:CircleIx m) := by
  have e : ∑ k ∈ range (2*m), f ((2*m+k:ℕ):CircleIx m) = ∑ k ∈ range (2*m), f (k:CircleIx m) := by
    rw [← sum_range_reflect (fun k => f (k:CircleIx m)) (2*m)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have a := mem_range.mp hk
    have h : ((2*m-1-k:ℕ):CircleIx m) = refl ((2*m+k:ℕ):CircleIx m) := by
      apply ZMod.val_injective
      rw [val_refl,ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)]
      omega
    rw [h,he]
  rw [val_sum,show range (4*m) = range (2*m+2*m) by congr 1;omega,Finset.sum_range_add,e,← two_mul]

def rowLength (m : ℕ) (full : Bool) := if full then 4*m else 2*m

theorem whole (full : Bool) {f : CircleIx m → ℝ} (he : full = false → ∀ i, f (refl i) = f i)
    (w : ℝ) :
    (∑ k ∈ range (rowLength m full), f (k:CircleIx m)) * (w / rowLength m full) =
    w * equip (CircleIx m) f := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  rw [equip_eq,ZMod.card]
  cases full
  · rw [half_sum (he rfl)]
    simp only [rowLength,Bool.false_eq_true,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  · rw [val_sum]
    simp only [rowLength,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat]
    field_simp

def reflectPerm (m : ℕ) : Equiv.Perm (CircleIx m) := ⟨refl,refl,refl_refl,refl_refl⟩

theorem perm_refl (f : CircleIx m → ℝ) :
    equip (CircleIx m) (fun i => f (refl i)) = equip (CircleIx m) f :=
  perm f (reflectPerm m)

theorem perm_add (f : CircleIx m → ℝ) (j : CircleIx m) :
    equip (CircleIx m) (fun i => f (i+j)) = equip (CircleIx m) f :=
  perm f (Equiv.addRight j)

theorem perm_sub (f : CircleIx m → ℝ) (j : CircleIx m) :
    equip (CircleIx m) (fun i => f (i-j)) = equip (CircleIx m) f := by
  simpa only [sub_eq_add_neg] using perm_add f (-j)

omit [NeZero m] in
theorem opposite_opposite (i : CircleIx m) (s : Bool) :
    i+opposite m s+opposite m s = i := by
  have e : ((2*m:ℕ):CircleIx m) + ((2*m:ℕ):CircleIx m) = 0 := by
    rw [← Nat.cast_add,show 2*m+2*m=4*m by ring,ZMod.natCast_self]
  cases s <;> simp only [opposite,add_assoc,e,Bool.false_eq_true,↓reduceIte,add_zero]

omit [NeZero m] in
theorem refl_opposite (i : CircleIx m) (s : Bool) :
    refl (i+opposite m s) = refl i + opposite m s := by
  rw [refl_add,sub_eq_iff_eq_add,opposite_opposite]

#print axioms whole
end Wheel
end N18.Majority
