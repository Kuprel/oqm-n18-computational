import N18.Radial.ChartNorth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice
open Real Mesh Fixed Fixed.Circle

def stride (s : ℕ) := down (Fixed.Circle.scale*s) 1000000

def pieces (s : ℕ) (w : ℤ) := max 1 (up (w+2) (stride s)).toNat

theorem pieces_pos (s : ℕ) (w : ℤ) : 0 < pieces s w :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

def design (s : ℕ) : Layout where
  rows i := pieces s (tick (i.val+1)-tick i.val)
  cols := pieces s pi57
  rp _ := pieces_pos _ _
  cp := pieces_pos _ _

theorem stride_ok {s : ℕ} (hs : 0 < s) :
    0 < stride s ∧ (stride s:ℝ) ≤ (Fixed.Circle.scale:ℝ)*Mesh.rad s := by
  constructor
  · have e := Int.ofNat_le.mpr (show 1 ≤ s by omega)
    have a : (1000000:ℤ) ≤ Fixed.Circle.scale * s := by
      unfold Fixed.Circle.scale
      omega
    unfold stride down
    omega
  · have h := down_le (Fixed.Circle.scale*s) (show (0:ℤ) < 1000000 by decide)
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] at h
    rw [Mesh.rad,← mul_div_assoc]
    exact (le_div_iff₀ (by norm_num)).mpr h

theorem resolution {s : ℕ} (hs : 0 < s) {a : ℝ} {w : ℤ} (h : captures w 2 a) :
    a / (pieces s w:ℝ) ≤ Mesh.rad s := by
  have ⟨hd,hd'⟩ := stride_ok hs
  have h₁ : (up (w+2) (stride s):ℝ) ≤ pieces s w := by
    have hr := Int.self_le_toNat (up (w+2) (stride s))
    have hr' : (up (w+2) (stride s)).toNat ≤ pieces s w := le_max_right _ _
    exact_mod_cast (hr.trans (Int.ofNat_le.mpr hr'))
  have h₂ := le_up (w+2) hd
  rw [Int.cast_add] at h₂
  have h₃ := h.2.trans (h₂.trans ((mul_le_mul_of_nonneg_right h₁ (Int.cast_pos.mpr hd).le).trans
    (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg _))))
  rw [div_le_iff₀ (Nat.cast_pos.mpr (pieces_pos s w))]
  apply le_of_mul_le_mul_right _ scale_pos
  exact h₃.trans_eq (by ring)

theorem design_north {s : ℕ} (hs : 0 < s) :
    (design s).grid.North (design s).weight (design s).payload (Layout.sizeError (Mesh.rad s)) :=
  (design s).north (fun i => resolution hs (span_ok (tick_ok i.val) (tick_ok (i.val+1))))

end Chart.Lattice
end
end N18.Interpolation.LabelLaw.Ball
