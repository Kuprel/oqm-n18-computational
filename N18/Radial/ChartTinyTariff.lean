import N18.Radial.ChartTinyCell
import N18.Radial.ChartTinyGain
import N18.Radial.ChartTinyTangent

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Schur Finset Bank N18.Interpolation.LabelLaw.Ball.Offers


/-- Integrated lower demand on a single strip. The initial linear
piece and the two later slope increments may each vanish. -/
structure Tariff where
  e : ℝ
  h : ℝ
  b : ℝ
  k : ℝ
  d : ℝ
  u : ℝ
  e0 : 0 ≤ e
  k0 : 0 ≤ k
  kb : k ≤ b
  d0 : 0 ≤ d
  u0 : 0 ≤ u

namespace Tariff
variable (F : Tariff)

def value := profile F.e F.h F.b F.k F.d F.u
def total := profileCost F.e F.h F.b F.k F.d F.u
def Dual (L P z : ℝ) := ∀ n ∈ Icc 0 L, 2*n*P - F.total n ≤ z*P^2
def Lower (L a : ℝ) := ∀ n ∈ Icc 0 L, a*n^2 ≤ F.total n

theorem continuous : Continuous F.value := by unfold value profile; fun_prop

theorem dual_of_lower {L a z : ℝ} (low : F.Lower L a) (ha : 0 < a)
    (hz : 1 ≤ z*a) (P : ℝ) : F.Dual L P z := by
  intro n hn
  refine (mul_le_mul_iff_left₀ ha).mp ?_
  linarith only [sq_nonneg (a*n-P),mul_le_mul_of_nonneg_left (low _ hn) ha.le,
    mul_le_mul_of_nonneg_right hz (sq_nonneg P)]

theorem selected (S : Strip) {l t : ℝ} (hl : l ≤ t)
    {A : Set Frame} (hm : MeasurableSet A) (sub : A ⊆ S.band l t)
    {P z : ℝ} (test : F.Dual (t-l) P z) :
    2*(∫ i in A, P-F.value (S.y i-l) ∂uniform) ≤ (S.weight*z)*P^2 := by
  obtain ⟨n,hn,he⟩ := S.length sub hl
  have hy : Integrable (fun i => S.y i-l) (uniform.restrict A) :=
    (S.y_int.sub (integrable_const l)).integrableOn
  have h0 : 0 ≤ᵐ[uniform.restrict A] fun i => S.y i-l := by
    filter_upwards [ae_restrict_mem hm] with i hi
    exact sub_nonneg.mpr (sub hi).1.1
  have hf : Integrable (fun i => F.value (S.y i-l)) (uniform.restrict A) :=
    (continuous_integrable (F.continuous.comp
      (S.y_cont.sub (continuous_const (y := l))))).integrableOn
  have low : S.weight*F.total n ≤ 2*(∫ i in A, F.value (S.y i-l) ∂uniform) :=
    profile_integral hy hf h0 hn.1 F.e0 F.k0 F.kb F.d0 F.u0 he (S.distribution sub)
      (ae_of_all _ fun _ => le_rfl)
  rw [integral_sub (integrable_const P) hf,integral_const,he,smul_eq_mul]
  linarith only [low,mul_le_mul_of_nonneg_left (test n hn) S.weight_nn]

theorem excess (S : Strip) {l t : ℝ} (hl : l ≤ t)
    {P z : ℝ} (test : F.Dual (t-l) P z) :
    2*(∫ i in S.band l t, max 0 (P-F.value (S.y i-l)) ∂uniform) ≤ (S.weight*z)*P^2 := by
  let f (i : Frame) := P-F.value (S.y i-l)
  let D := {i | 0 ≤ f i}
  have cf : Continuous f :=
    continuous_const.sub (F.continuous.comp (S.y_cont.sub continuous_const))
  have md : MeasurableSet D := measurableSet_le measurable_const cf.measurable
  have e : (fun i => max 0 (P-F.value (S.y i-l))) = D.indicator f := by
    funext i
    change max 0 (f i) = _
    by_cases g : i ∈ D
    · rw [indicator_of_mem g,max_eq_right g]
    · rw [indicator_of_notMem g,max_eq_left ((not_le.mp g).le)]
  rw [e, integral_indicator md, Measure.restrict_restrict md]
  exact F.selected S hl (md.inter (S.band_meas l t)) Set.inter_subset_right test

end Tariff

/-- The reduction from a continuum of sites to one scalar inequality
per strip even when some or all of the sites are removed by trimming. -/
theorem Rating.strip {A : Set Table} {d : Table → ℝ} {p h u : Axis → ℝ}
    (s b : Bool) (S : Strip) (F : Tariff) {l t z : ℝ}
    (hl : l ≤ t) (hp : ∀ i, 0 < p i) (hh : ∀ i, 0 ≤ h i) (hz : 0 ≤ z)
    (cover : ∀ x ∈ A, ∃ R ∈ S.band l t, x = tag s b R ∧
      (∀ i, mark i x ≤ h i) ∧ F.value (S.y R-l) ≤ d x)
    (check : ∀ q, Eligible u q → F.Dual (t-l) (∑ i, h i*q i) z) :
    Rating A d u p (fun i => S.weight*z*(∑ j, h j*p j)*h i) := by
  refine Rating.cell hp hh (mul_nonneg S.weight_nn hz) fun q hq => ?_
  let P := ∑ i, h i*q i
  have hi : Integrable (fun R => max 0 (P-F.value (S.y R-l))) uniform :=
    continuous_integrable (continuous_const.max (continuous_const.sub
      (F.continuous.comp (S.y_cont.sub continuous_const))))
  refine Major.tile s b _ (S.band_meas l t) _ hi (fun _ => le_max_left _ _) ?_ ?_
  · intro x hx
    obtain ⟨R,hr,e,m,f⟩ := cover x hx
    exact ⟨R,hr,e,(sub_le_sub (hq.le m) f).trans (le_max_right _ _)⟩
  have a := F.excess S hl (check q hq)
  change 2*(∫ i in S.band l t, max 0 (P-F.value (S.y i-l)) ∂uniform) ≤ _ at a
  linarith only [a]

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
