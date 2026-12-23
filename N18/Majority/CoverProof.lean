import N18.Majority.FenceBounds

/-! # A certificate on boxes cut along any of the three axes -/
noncomputable section
namespace N18.Majority.Fence
open Harmonic (coord coord_mono H U quoteAt u_pos)
open Harmonic.Shield

variable {w : Field} {e : EdgeData} {d : Box} {j : Seg} {n : ℕ}
variable {c s t h u v z y x : ℝ}

theorem testBox_ok (g : Covers e c s t h u v)
    (hlr : d.l < d.r) (hu : d.r ≤ U)
    (hl : coord d.l ≤ z) (hr : z ≤ coord d.r)
    (ha : (d.a:ℝ) ≤ u) (hb : u ≤ d.b) (hp : (d.p:ℝ) ≤ v) (hq : v ≤ d.q)
    (hx : |x| ≤ 1) (hy : 0 ≤ y) (he : z^2+y^2=1)
    (hw : testBox w e j d = true) :
    w.raw j z u v x ≤ factor j * (H * quoteAt false (c*z) (t*z+s*h*y*x)) := by
  simp only [testBox,Bool.or_eq_true,decide_eq_true_eq] at hw
  have k := hw.resolve_left (g.reachable hp hq)
  have hl' := four_sides k hx hl hr ha hb hp hq
  exact hl'.trans (mul_le_mul_of_nonneg_left
    (lines_ok (g.frame ha hp hq) hl hr hu (Nat.zero_lt_of_lt hlr) hy he x) (factor_pos _).le)

theorem cover_ok (g : Covers e c s t h u v) (hx : |x| ≤ 1) (hy : 0 ≤ y) (he : z^2+y^2=1)
    (hlr : d.l < d.r) (hu : d.r ≤ U)
    (hl : coord d.l ≤ z) (hr : z ≤ coord d.r)
    (ha : (d.a:ℝ) ≤ u) (hb : u ≤ d.b) (hp : (d.p:ℝ) ≤ v) (hq : v ≤ d.q)
    (hw : cover w e j d n = true) :
    w.raw j z u v x ≤ factor j * (H * quoteAt false (c*z) (t*z+s*h*y*x)) := by
  induction n generalizing d with
  | zero => simp only [cover,Bool.false_eq_true] at hw
  | succ n ih =>
    rw [cover] at hw
    split at hw
    · exact testBox_ok g hlr hu hl hr ha hb hp hq hx hy he ‹_›
    split at hw
    · rw [Bool.and_eq_true] at hw
      rcases le_total u (((d.a+d.b)/2:ℕ):ℝ) with e|e
      · exact ih (d:={d with b := (d.a+d.b)/2}) hlr hu hl hr ha e hp hq hw.1
      · exact ih (d:={d with a := (d.a+d.b)/2}) hlr hu hl hr e hb hp hq hw.2
    split at hw
    · rw [Bool.and_eq_true] at hw
      rcases le_total v (((d.p+d.q)/2:ℕ):ℝ) with e|e
      · exact ih (d:={d with q := (d.p+d.q)/2}) hlr hu hl hr ha hb hp e hw.1
      · exact ih (d:={d with p := (d.p+d.q)/2}) hlr hu hl hr ha hb e hq hw.2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
    obtain ⟨⟨⟨h1,h2⟩,w1⟩,w2⟩ := hw
    rcases le_total z (coord ((d.l+d.r)/2)) with e|e
    · exact ih (d:={d with r := (d.l+d.r)/2}) h1 (h2.le.trans hu) hl e ha hb hp hq w1
    · exact ih (d:={d with l := (d.l+d.r)/2}) h2 hu e hr ha hb hp hq w2

#print axioms cover_ok
end N18.Majority.Fence
