import N18.Majority.Crossings
import N18.Majority.Marks

/-! # Interpolating the price on the three axes of a box -/
noncomputable section
namespace N18.Majority.Fence
open Harmonic (Mix H U coord u_pos h_pos)
open Harmonic.Shield

def dil : ℝ := 100004/100000
def ax (x : ℝ) := x/dil
def ay (x : ℝ) := (2*x^2-1)/dil

def blend (u a b : ℝ) := (64-u)*a + u*b
def column (j : Seg) (w : Quote) (z x : ℝ) :=
  ((R j:ℝ)-U*z)*plane (w (index j.castSucc)) (ax x) (ay x) +
  (U*z-(L j:ℝ))*plane (w (index j.succ)) (ax x) (ay x)

def Field.raw (w : Field) (j : Seg) (z u v x : ℝ) :=
  blend u (blend v (column j w.la z x) (column j w.lb z x))
    (blend v (column j w.ra z x) (column j w.rb z x))

def factor (j : Seg) : ℝ := ((R j:ℝ)-L j)*64*64

theorem seg_strict (j : Seg) : L j < R j := by
  revert j
  decide

theorem seg_top (j : Seg) : R j ≤ U := by
  revert j
  decide

theorem factor_pos (j : Seg) : 0 < factor j := by
  unfold factor
  have h : (L j:ℝ) < R j := by exact_mod_cast seg_strict j
  have := sub_pos.mpr h
  positivity

theorem plane_inter (d n : ℤ) (a b : Coeff) (x y : ℝ) :
    plane (interpI d n a b) x y = ((d:ℝ)-n)*plane a x y + n*plane b x y := by
  unfold plane interpI
  push_cast
  ring

theorem plane_z (j : Seg) (w : Quote) (z : ℕ) (x : ℝ) :
    plane (variableAt j w z) (ax x) (ay x) = column j w (coord z) x := by
  rw [variableAt,plane_inter,column,coord,mul_div_cancel₀ _ u_pos.ne']
  push_cast
  ring

theorem poly_raw (w : Field) (j : Seg) (z u v : ℕ) (x : ℝ) :
    value (polyAt (w.atZ j z u v)) x = U * (100004:ℝ)*w.raw j (coord z) u v x := by
  have core (a : Coeff) : value (polyAt a) x = U * (100004:ℝ) * plane a (ax x) (ay x) := by
    simp only [polyAt,value,plane,ax,ay,dil]
    push_cast
    ring
  rw [core,Field.atZ]
  simp only [plane_inter,plane_z,Field.raw,blend,Int.cast_natCast,Int.cast_ofNat]

variable {w : Field} {j : Seg} {a : Lines} {z u v : ℕ} {x : ℝ}
theorem one_corner (h : corner w j a z u v = true) (hx : |x| ≤ 1) :
    w.raw j (coord z) u v x ≤ factor j * (a.limit x * coord z) := by
  simp only [corner,Bool.and_eq_true] at h
  have hp : 0 ≤ (R j:ℤ) - L j := sub_nonneg.mpr (Int.ofNat_le.mpr (seg_strict j).le)
  have hd := both (by positivity) h.1 h.2 hx
  rw [poly_raw] at hd
  push_cast at hd
  apply le_of_mul_le_mul_left _ (show 0 < (U:ℝ)*100004 by have := u_pos; positivity)
  exact hd.trans_eq (by unfold factor coord; have := u_pos; field_simp)

theorem column_mix (w : Quote) (j : Seg) (z z' x : ℝ) (m : Mix) :
    column j w (m.avg z z') x = m.avg (column j w z x) (column j w z' x) := by
  simp only [column,m.add,m.mul,m.sub,m.same,m.const_mul]

theorem blend_mix (u a b c d : ℝ) (m : Mix) :
    blend u (m.avg a b) (m.avg c d) = m.avg (blend u a c) (blend u b d) := by
  simp only [blend,m.add,m.const_mul]

theorem mix_blend (u v a b : ℝ) (m : Mix) :
    blend (m.avg u v) a b = m.avg (blend u a b) (blend v a b) := by
  simp only [blend,m.add,m.mul,m.sub,m.same]

variable {d : Box} {t b y : ℝ}

theorem one_side (h : side w j d a u v = true) (hx : |x| ≤ 1)
    (hl : coord d.l ≤ y) (hr : y ≤ coord d.r) :
    w.raw j y u v x ≤ factor j * (a.limit x * y) := by
  rw [side,Bool.and_eq_true] at h
  obtain ⟨m,rfl⟩ := Mix.get hl hr
  simpa only [Field.raw,column_mix,blend_mix,m.const_mul] using
    m.mono (one_corner h.1 hx) (one_corner h.2 hx)

theorem pair_sides (h : side w j d a u d.p = true) (h' : side w j d a u d.q = true)
    (hx : |x| ≤ 1) (hl : coord d.l ≤ y) (hr : y ≤ coord d.r)
    (hp : (d.p:ℝ) ≤ t) (hq : t ≤ d.q) :
    w.raw j y u t x ≤ factor j * (a.limit x * y) := by
  obtain ⟨m,rfl⟩ := Mix.get hp hq
  simpa only [Field.raw,mix_blend,blend_mix] using
    m.upper (one_side h hx hl hr) (one_side h' hx hl hr)

theorem four_sides
    (h : (side w j d a d.a d.p && side w j d a d.a d.q &&
      side w j d a d.b d.p && side w j d a d.b d.q) = true)
    (hx : |x| ≤ 1) (hl : coord d.l ≤ y) (hr : y ≤ coord d.r)
    (ha : (d.a:ℝ) ≤ b) (hb : b ≤ d.b) (hp : (d.p:ℝ) ≤ t) (hq : t ≤ d.q) :
    w.raw j y b t x ≤ factor j * (a.limit x * y) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨m,rfl⟩ := Mix.get ha hb
  simpa only [Field.raw,mix_blend] using
    m.upper (pair_sides h.1.1.1 h.1.1.2 hx hl hr hp hq)
    (pair_sides h.1.2 h.2 hx hl hr hp hq)

#print axioms four_sides
end N18.Majority.Fence
