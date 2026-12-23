import N18.Harmonic.PriceLines

/-!
# All-price verification on latitude, tilt and bias rectangles
-/
noncomputable section
namespace N18.Harmonic.Shield
open Tiny

variable {m : Bool} {c s t h z y x : ℝ} {j : Segment} {w : Offer}
variable {l r n : ℕ} {f : Frame}

theorem partition_ok (hf : Encloses f c s t h)
    (hl : knot j.castSucc ≤ l) (hr : r ≤ knot j.succ) (hlr : l < r)
    (hz : coord l ≤ z) (hz' : z ≤ coord r) (hy : 0 ≤ y) (he : z^2+y^2=1)
    (hx : |x| ≤ 1) (hp : partition m j w f l r n = true) :
    pairing (mark w) (atomAt z (ax m x) (ay m x)) ≤ quoteAt false (c*z) (t*z+s*h*y*x) := by
  induction n generalizing l r with
  | zero => simp [partition] at hp
  | succ n ih =>
    rw [partition] at hp
    dsimp only at hp
    split at hp
    · rename_i h
      rw [Bool.and_eq_true] at h
      have hu : r ≤ U := by
        have h := hr.trans (knot_mono.monotone (Fin.le_last _))
        exact h.trans_eq (show knot (Fin.last 13) = U by decide)
      apply le_of_mul_le_mul_left _ h_pos
      exact (span_ok hl hr hz hz' hx h.1 h.2).trans (lines_ok hf hz hz' hu
        (Nat.zero_lt_of_lt hlr) hy he x)
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
      obtain ⟨⟨⟨ha,hb⟩,p⟩,q⟩ := hp
      rcases le_total z (coord ((l+r)/2)) with e|e
      · exact ih hl (hb.le.trans hr) ha hz e p
      · exact ih (hl.trans ha.le) hr hb e hz' q

theorem test_ok (hf : Encloses f c s t h) (hz : 0 ≤ z) (hy : 0 ≤ y) (he : z^2+y^2=1)
    (hx : |x| ≤ 1) (hp : test m w f = true) :
    pairing (mark w) (atomAt z (ax m x) (ay m x)) ≤ quoteAt false (c*z) (t*z+s*h*y*x) := by
  obtain ⟨j,hl,hr⟩ := knot_covered hz (by nlinarith [sq_nonneg y])
  exact partition_ok hf le_rfl le_rfl (knot_mono Fin.castSucc_lt_succ) hl hr hy he hx
    (List.all_eq_true.mp hp j (List.mem_finRange _))

variable {a b : Law} {g : Grid} {v v' : String}

def Protected (m : Bool) (c s t h : ℝ) (k : Ix → ℝ) :=
  ∀ z y x : ℝ, 0 ≤ z → 0 ≤ y → z^2+y^2=1 → |x| ≤ 1 →
    pairing k (atomAt z (ax m x) (ay m x)) ≤ quoteAt false (c*z) (t*z+s*h*y*x)

theorem protect_ok (hg : Checked m g) (d : Between a b c s)
    (w : Through (extended g.tilt) t h) (hc : a.C ≤ c)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (he : t^2+h^2=1)
    (hp : protect m a b g v v' = true) :
    Protected m c s t h (mark (prices v.toUTF8 w.p)) ∧
    Protected m c s t h (mark (prices v.toUTF8 w.q)) ∧
    Protected m c s t h (mark (prices v'.toUTF8 w.p)) ∧
    Protected m c s t h (mark (prices v'.toUTF8 w.q)) := by
  have hf := frame_ok d w (w.pair.test hg.track) hc ht hh he
  unfold protect at hp
  have h := w.pair.test hp
  simp only [square,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  exact ⟨fun _ _ _ hz hy he hx => test_ok hf hz hy he hx h₁,
    fun _ _ _ hz hy he hx => test_ok hf hz hy he hx h₂,
    fun _ _ _ hz hy he hx => test_ok hf hz hy he hx h₃,
    fun _ _ _ hz hy he hx => test_ok hf hz hy he hx h₄⟩

#print axioms protect_ok
end N18.Harmonic.Shield
