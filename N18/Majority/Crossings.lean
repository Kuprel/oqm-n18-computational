import N18.Majority.Fence
import N18.Harmonic.PriceLines

/-! # Closed branches at a clipped breakpoint -/
noncomputable section
namespace N18.Majority.Fence
open Harmonic.Shield
open Harmonic.Tiny (Poly)
variable {p : Poly} {k : ℤ} {a : Lines} {u : ℝ}

theorem left_bound (hk : 0 ≤ k) (h : negative p k a = true)
    (hl : 0 ≤ u) (hr : u ≤ 1) : value p u ≤ k*a.minus u := by
  let v := if a.useHi then hits (a.t-a.c) a.hi else first
  let w := hits (a.top+a.c) a.lo
  have hv : v.ok := by unfold v;split;exact hits_ok ..;norm_num [RatPt.ok,first]
  have hw : w.ok := hits_ok ..
  simp only [negative,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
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
  by_cases e' : u ≤ w.val ∧ v.n*w.d ≠ w.n*v.d
  · refine (below_line hv hw (h.1.2.resolve_left e'.2) h₀ e'.1).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Int.cast_nonneg hk)
    simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_zero,zero_mul,add_zero]
    exact (le_max_left ..).trans (le_max_left ..)
  have hwv : v.n*w.d = w.n*v.d → v.val = w.val := by
    intro he
    exact (div_eq_div_iff (Int.cast_pos.mpr hv).ne' (Int.cast_pos.mpr hw).ne').mpr
      (by exact_mod_cast he)
  have hlw : w.val ≤ u := by
    by_contra! h'
    exact e' ⟨h'.le,fun h'' => (not_lt.mpr ((hwv h'').symm.le.trans h₀)) h'⟩
  have h₁ : w.n ≠ w.d := by
    intro he
    have he' := one_val hw he
    have heq := hwv (of_not_not fun hn => e' ⟨hr.trans_eq he'.symm,hn⟩)
    have hv' := heq.trans he'
    refine e ⟨fun h => ?_,hr.trans_eq hv'.symm⟩
    exact zero_ne_one ((zero_val h).symm.trans hv')
  refine (below_line hw (y:=last) (by norm_num [RatPt.ok,first,last]) (h.2.resolve_left h₁)
    hlw (by rwa [last_val])).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Int.cast_nonneg hk)
  push_cast
  exact (le_max_right ..).trans (le_max_left ..)

theorem both (hk : 0 ≤ k) (h : positiveSide p k a = true)
    (h' : negative (opposite p) k a = true) (hu : |u| ≤ 1) : value p u ≤ k*a.limit u := by
  unfold Lines.limit
  split
  · exact positive_bound hk h ‹_› (abs_le.mp hu).2
  · have hv := left_bound (u:=-u) hk h' (by linarith) (by linarith [(abs_le.mp hu).1])
    exact le_trans (le_of_eq (by simp [value,opposite])) hv


#print axioms both
end N18.Majority.Fence
