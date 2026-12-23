import N18.Harmonic.Shield
import N18.Harmonic.Blend

/-!
# Exact comparison of a quadratic with a line on a real interval
-/
noncomputable section
namespace N18.Harmonic.Shield
open Tiny

def RatPt.val (p : RatPt) : ℝ := (p.n:ℝ)/p.d
def RatPt.ok (p : RatPt) := 0 < p.d

theorem hits_ok (n d : ℤ) : (hits n d).ok := by
  simp only [hits,RatPt.ok]
  split_ifs <;> simp [first,last]
  omega

@[simp] theorem first_val : first.val = 0 := by norm_num [first,RatPt.val]
@[simp] theorem last_val : last.val = 1 := by norm_num [last,RatPt.val]

theorem zero_val {x : RatPt} (h : x.n = 0) : x.val = 0 := by
  rw [RatPt.val,h,Int.cast_zero,zero_div]

theorem one_val {x : RatPt} (hx : x.ok) (h : x.n = x.d) : x.val = 1 := by
  have hp : (0:ℝ) < x.d := Int.cast_pos.mpr hx
  rw [RatPt.val,h,div_self hp.ne']

def value (p : Poly) (x : ℝ) : ℝ := p.c*x^2+p.b*x+p.a

variable {p : Poly} {x y : RatPt} {u : ℝ}

theorem evalAt_ok (hx : x.ok) (h : evalAt p x ≤ 0) : value p x.val ≤ 0 := by
  unfold evalAt at h
  have ht := Int.cast_nonpos (R:=ℝ) |>.mpr h
  push_cast at ht
  have hp : (0:ℝ) < x.d := Int.cast_pos.mpr hx
  unfold value RatPt.val
  field_simp
  linarith only [ht]

theorem convex_bound {a b : ℝ} (hc : 0 ≤ p.c)
    (ha : value p a ≤ 0) (hb : value p b ≤ 0) (hl : a ≤ u) (hr : u ≤ b) :
    value p u ≤ 0 := by
  obtain ⟨z,rfl⟩ := Mix.get hl hr
  refine le_trans ?_ (z.upper ha hb)
  unfold value
  rw [z.add,z.add,z.same,z.const_mul,z.const_mul]
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (z.square ..) (Int.cast_nonneg hc)) _) _

theorem nonpositive_sound (hx : x.ok) (hy : y.ok) (h : nonpositive p x y = true)
    (hl : x.val ≤ u) (hr : u ≤ y.val) : value p u ≤ 0 := by
  simp only [nonpositive,decide_eq_true_eq] at h
  obtain ⟨he,hf,h⟩ := h
  have h1 := evalAt_ok hx he
  have h2 := evalAt_ok hy hf
  by_cases hv : 0 ≤ p.c
  · exact convex_bound hv h1 h2 hl hr
  have hn : (p.c:ℝ) < 0 := Int.cast_lt_zero.mpr (lt_of_not_ge hv)
  rcases h.resolve_left hv with h|h|h
  · have hh := Int.cast_le (R:=ℝ) |>.mpr h
    push_cast at hh
    have hp : (0:ℝ) < x.d := Int.cast_pos.mpr hx
    have e : (p.b:ℝ)+2*p.c*x.val ≤ 0 := by
      unfold RatPt.val
      field_simp
      linarith only [hh]
    have hh' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) e
    unfold value at h1 ⊢
    linarith only [h1,hh',mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg (u-x.val))]
  · have hh := Int.cast_le (R:=ℝ) |>.mpr h
    push_cast at hh
    have hp : (0:ℝ) < y.d := Int.cast_pos.mpr hy
    have e : 0 ≤ (p.b:ℝ)+2*p.c*y.val := by
      unfold RatPt.val
      field_simp
      linarith only [hh]
    have hh' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) e
    unfold value at h2 ⊢
    linarith only [h2,hh',mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg (u-y.val))]
  · have hh := Int.cast_le (R:=ℝ) |>.mpr h
    push_cast at hh
    apply nonpos_of_mul_nonpos_right _ (neg_pos.mpr hn)
    unfold value
    linarith only [hh,sq_nonneg (2*(p.c:ℝ)*u+p.b)]

theorem below_line {k d e : ℤ} (hx : x.ok) (hy : y.ok)
    (h : nonpositive (line p k d e) x y = true) (hl : x.val ≤ u) (hr : u ≤ y.val) :
    value p u ≤ k*((d:ℝ)+e*u) := by
  have z := nonpositive_sound hx hy h hl hr
  unfold value line at z
  push_cast at z
  unfold value
  linarith only [z]

#print axioms below_line
end N18.Harmonic.Shield
