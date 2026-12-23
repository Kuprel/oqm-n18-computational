import N18.Harmonic.MixPrices
/-!
# Bounding the price of a cut, including the degenerate longitude
-/
noncomputable section
namespace N18.Harmonic
open Radial

variable {m : Bool} {p c s t h : ℝ} {v w : Vec} {u : Direction}

theorem Shield.Protected.mix (hv : Shield.Protected m c s t h v)
    (hw : Shield.Protected m c s t h w) (a : Mix) : Shield.Protected m c s t h (a.vec v w) := by
  intro z y x hz hy he hx
  rw [a.pair]
  exact a.upper (hv _ _ _ hz hy he hx) (hw _ _ _ hz hy he hx)

theorem Flat.polar_average (hv : Flat v) (z : ℝ) (m : Bool) :
    4 * pairing v (atomAt z 0 0) =
      2*pairing v (atomAt z (ax m 0) (ay m 0)) +
      pairing v (atomAt z (ax m 1) (ay m 1)) +
      pairing v (atomAt z (ax m (-1)) (ay m (-1))) := by
  obtain ⟨a,b,c,h⟩ := hv.plane z
  cases m <;> simp only [h,ax,ay,Bool.false_eq_true,↓reduceIte] <;> ring

theorem Shield.Protected.at_pole (hv : Flat v) (hp : Shield.Protected m c s t h v)
    (z : ℝ) (hz : 0 ≤ z) (he : z^2+(0:ℝ)^2=1) :
    pairing v (atomAt z 0 0) ≤ quoteAt false (c*z) (t*z) := by
  have h0 := hp z 0 0 hz le_rfl he (by norm_num)
  have h1 := hp z 0 1 hz le_rfl he (by norm_num)
  have h2 := hp z 0 (-1) hz le_rfl he (by norm_num)
  simp only [mul_zero,zero_mul,add_zero] at h0 h1 h2
  linarith only [h0,h1,h2,hv.polar_average z m]

theorem safe_cost (a : Axis u) (hv : Flat v)
    (hp : Shield.Protected m (bias p) (scale p) |u.z| a.h v) (x : E) :
    a.A.cost m v x ≤ need p u false x := by
  rw [a.A.cost_eq,need_formula a]
  by_cases h : lengthMass x = 0
  · rw [h,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (length_nonneg x)
  by_cases he : lengthMass x * Y x = 0
  · have hy := (mul_eq_zero.mp he).resolve_left h
    have e : a.A.F m x = atomAt (Z x) 0 0 := by
      simp [Az.F,Az.X,Az.V,Az.wave,Az.sn,Az.cs,ax,he]
    rw [e,hy,mul_zero,zero_mul,add_zero]
    exact hp.at_pole hv (Z x) (Z_nn x) (by simpa only [hy] using ZY x)
  rw [Az.F,a.A.V_eq m x he]
  exact hp (Z x) (Y x) _ (Z_nn x) (Y_nn x) (ZY x) (a.A.bound x)

theorem cut_floor (a : Axis u) (hp : 1/2 < p) (hv : Flat v)
    (hk : Shield.Protected m (bias p) (scale p) |u.z| a.h v)
    {S : Set E} (hs : MeasurableSet S) (T : Set E) :
    pairing v (a.A.take m S) ≤ CutCost p u S T := by
  rw [← a.A.take_pair _ _ hs,CutCost]
  refine le_add_of_le_of_nonneg ?_ (portion_nn T (need_nn hp u true))
  refine avg_mono ((a.A.cost_int m v).indicator hs) ((need_int p u false).indicator hs) ?_
  intro x
  by_cases h : x ∈ S
  · simpa only [Set.indicator_of_mem h] using safe_cost a hv hk x
  simp [h]

#print axioms cut_floor
end N18.Harmonic
