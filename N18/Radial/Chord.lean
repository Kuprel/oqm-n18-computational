import N18.Radial.Quadratic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace N18.Interpolation.Chord
noncomputable section

/-- Freeze the signs of the complementary demand at the direction being tested.
Only the frozen function needs derivatives. -/
def Support (g : ℝ → ℝ) (K a b : ℝ) : Prop :=
  ∀ x ∈ Set.Icc a b, ∃ f d e : ℝ → ℝ,
    g x = f x ∧ f a ≤ g a ∧ f b ≤ g b ∧ ContinuousOn f (Set.Icc a b) ∧
    ∀ y ∈ interior (Set.Icc a b), HasDerivAt f (d y) y ∧ HasDerivAt d (e y) y ∧ -K ≤ e y

theorem corrected {f d e : ℝ → ℝ} {K a b : ℝ}
    (hc : ContinuousOn f (Set.Icc a b))
    (h : ∀ y ∈ interior (Set.Icc a b), HasDerivAt f (d y) y ∧
      HasDerivAt d (e y) y ∧ -K ≤ e y) :
    ConvexOn ℝ (Set.Icc a b) (fun x => f x + K/2 * x^2) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => d x + K*x)
    (f'' := fun x => e x + K) (convex_Icc a b) (hc.add (by fun_prop)) ?_ ?_ ?_
  · intro y hy
    apply HasDerivAt.hasDerivWithinAt
    convert (h y hy).1.add (((hasDerivAt_id' y).pow 2).const_mul (K/2)) using 1
    · rfl
    · ring
  · intro y hy
    apply HasDerivAt.hasDerivWithinAt
    convert (h y hy).2.1.add ((hasDerivAt_id' y).const_mul K) using 1
    · rfl
    · ring
  · intro y hy
    linarith only [(h y hy).2.2]

theorem along {g : ℝ → ℝ} {K a b R : ℝ} (h : Support g K a b) (hk : 0 ≤ K)
    (hab : a ≤ b) (ha : g a ≤ R) (hb : g b ≤ R)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    g (blend t a b) ≤ R + K * (b-a)^2 / 8 := by
  have hn : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have hl : a ≤ blend t a b := by
    unfold blend
    linarith only [mul_nonneg ht (sub_nonneg.mpr hab)]
  have hh : blend t a b ≤ b := by
    unfold blend
    linarith only [mul_nonneg hn (sub_nonneg.mpr hab)]
  obtain ⟨f,d,e,hf,fa,fb,hc,hd⟩ := h _ ⟨hl,hh⟩
  have cv := (corrected hc hd).2 (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    hn ht (by ring)
  simp only [smul_eq_mul] at cv
  have hp : 0 ≤ K * (b-a)^2 * (2*t-1)^2 := by positivity
  rw [hf]
  unfold blend
  linarith only [cv, hp, mul_le_mul_of_nonneg_left (fa.trans ha) hn,
    mul_le_mul_of_nonneg_left (fb.trans hb) ht]

theorem segment {g : ℝ → ℝ} {K a b R : ℝ} (h : Support g K a b) (hk : 0 ≤ K)
    (ha : g a ≤ R) (hb : g b ≤ R) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    g x ≤ R + K * (b-a)^2 / 8 := by
  have hab := hx.1.trans hx.2
  rcases hab.eq_or_lt with he | hs
  · have ex := le_antisymm hx.2 (he ▸ hx.1 : b ≤ x)
    simpa [ex,he] using hb
  have hd := sub_pos.mpr hs
  have ht := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have ht' : (x-a)/(b-a) ≤ 1 := (div_le_one hd).2 (by linarith only [hx.2])
  have eq : blend ((x-a)/(b-a)) a b = x := by
    unfold blend
    field_simp
    ring
  simpa only [eq] using along h hk hab ha hb ht ht'

theorem rectangle {g : ℝ → ℝ → ℝ} {c d a b K L R : ℝ}
    (hc : ∀ y ∈ Set.Icc a b, Support (fun z => g z y) K c d)
    (hl : Support (g c) L a b) (hr : Support (g d) L a b)
    (hk : 0 ≤ K) (hL : 0 ≤ L)
    (gca : g c a ≤ R) (gcb : g c b ≤ R) (gda : g d a ≤ R) (gdb : g d b ≤ R)
    {x y : ℝ} (hx : x ∈ Set.Icc c d) (hy : y ∈ Set.Icc a b) :
    g x y ≤ R + L * (b-a)^2 / 8 + K * (d-c)^2 / 8 :=
  segment (hc _ hy) hk (segment hl hL gca gcb hy) (segment hr hL gda gdb hy) hx

theorem pilot {g : ℝ → ℝ → ℝ} {a b : ℝ}
    (hc : ∀ y ∈ Set.Icc a b, Support (fun z => g z y) 33 (3/100) (4/100))
    (hl : Support (g (3/100)) (71/5) a b) (hr : Support (g (4/100)) (71/5) a b)
    (ha : b-a ≤ 7/450)
    (gca : g (3/100) a ≤ -1/1000) (gcb : g (3/100) b ≤ -1/1000)
    (gda : g (4/100) a ≤ -1/1000) (gdb : g (4/100) b ≤ -1/1000)
    {x y : ℝ} (hx : x ∈ Set.Icc (3/100) (4/100)) (hy : y ∈ Set.Icc a b) :
    g x y ≤ -3/20000 := by
  have r := rectangle hc hl hr (by norm_num) (by norm_num) gca gcb gda gdb hx hy
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr (hy.1.trans hy.2)) ha 2
  linarith only [r,hh]

end
end N18.Interpolation.Chord
