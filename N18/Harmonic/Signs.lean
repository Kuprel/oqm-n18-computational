import N18.Harmonic.Quadratic

/-! # The two signs of the first cosine -/
noncomputable section
namespace N18.Harmonic.Shield
open Tiny

def Lines.left (a : Shield.Lines) (u : ℝ) : ℝ :=
  ((a.c:ℝ)+a.t) - a.hi*u

def Lines.plus (a : Shield.Lines) (u : ℝ) : ℝ :=
  max (2*(a.c:ℝ)) ((a.c:ℝ)+a.t+a.lo*u)

def Lines.minus (a : Shield.Lines) (u : ℝ) : ℝ :=
  max (max (2*(a.c:ℝ)) ((a.c:ℝ)-a.top+a.lo*u))
    (if a.useHi then a.left u else 2*(a.c:ℝ))

def Lines.limit (a : Shield.Lines) (x : ℝ) : ℝ :=
  if 0 ≤ x then a.plus x else a.minus (-x)

variable {p : Poly} {k : ℤ} {a : Shield.Lines} {u : ℝ}

theorem positive_bound (hk : 0 ≤ k) (h : positiveSide p k a = true)
    (hl : 0 ≤ u) (hr : u ≤ 1) : value p u ≤ k*a.plus u := by
  let v := hits (a.c-a.t) a.lo
  have hv : v.ok := hits_ok ..
  simp only [positiveSide,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  by_cases e : v.n ≠ 0 ∧ u ≤ v.val
  · refine (below_line (x:=first) (y:=v) (by norm_num [RatPt.ok,first,last]) hv (h.1.resolve_left e.1)
      (by rwa [first_val]) e.2).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Int.cast_nonneg hk)
    simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_zero,zero_mul,add_zero]
    exact le_max_left ..
  have h₀ : v.val ≤ u := by
    by_cases he : v.n = 0
    · rwa [zero_val he]
    exact le_of_not_ge fun hv' => e ⟨he,hv'⟩
  have h₁ : v.n ≠ v.d := by
    intro he
    exact e ⟨by have ht : 0 < v.d := hv;omega,by rwa [one_val hv he]⟩
  refine (below_line hv (y:=last) (by norm_num [RatPt.ok,first,last]) (h.2.resolve_left h₁)
    h₀ (by rwa [last_val])).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Int.cast_nonneg hk)
  push_cast
  exact le_max_right ..

theorem negative_bound (hk : 0 ≤ k) (h : negativeSide p k a = true)
    (hl : 0 ≤ u) (hr : u ≤ 1) : value p u ≤ k*a.minus u := by
  let v := if a.useHi then hits (a.t-a.c) a.hi else first
  let w := hits (a.top+a.c) a.lo
  have hv : v.ok := by unfold v;split;exact hits_ok ..;norm_num [RatPt.ok,first]
  have hw : w.ok := hits_ok ..
  simp only [negativeSide,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  by_cases e : v.n ≠ 0 ∧ u ≤ v.val
  · have ha : a.useHi = true := by
      by_contra hn
      exact e.1 (by simp [v,hn,first])
    refine (below_line (x:=first) (y:=v) (by norm_num [RatPt.ok,first,last]) hv (h.1.1.resolve_left e.1)
      (by rwa [first_val]) e.2).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Int.cast_nonneg hk)
    rw [Lines.minus,if_pos ha]
    push_cast
    simpa only [Lines.left,sub_eq_add_neg,neg_mul] using
      (le_max_right (max (2*(a.c:ℝ)) ((a.c:ℝ)-a.top+a.lo*u)) (a.left u))
  have h₀ : v.val ≤ u := by
    by_cases he : v.n = 0
    · rwa [zero_val he]
    exact le_of_not_ge fun hv' => e ⟨he,hv'⟩
  rcases le_or_gt u w.val with e'|e'
  · refine (below_line hv hw h.1.2 h₀ e').trans ?_
    apply mul_le_mul_of_nonneg_left _ (Int.cast_nonneg hk)
    simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_zero,zero_mul,add_zero]
    exact (le_max_left ..).trans (le_max_left ..)
  have h₁ : w.n ≠ w.d := fun he => not_lt.mpr hr (by rwa [one_val hw he] at e')
  refine (below_line hw (y:=last) (by norm_num [RatPt.ok,first,last]) (h.2.resolve_left h₁)
    e'.le (by rwa [last_val])).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Int.cast_nonneg hk)
  push_cast
  exact (le_max_right ..).trans (le_max_left ..)

theorem both_sides (hk : 0 ≤ k) (h : positiveSide p k a = true)
    (h' : negativeSide (opposite p) k a = true) (hu : |u| ≤ 1) : value p u ≤ k*a.limit u := by
  unfold Lines.limit
  split
  · exact positive_bound hk h ‹_› (abs_le.mp hu).2
  · have hv := negative_bound (u:=-u) hk h' (by linarith) (by linarith [(abs_le.mp hu).1])
    exact le_trans (le_of_eq (by simp [value,opposite])) hv

#print axioms both_sides
end N18.Harmonic.Shield
