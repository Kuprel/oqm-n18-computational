import N18.Majority.SphericalAngles

/-!
# The northern absolute projection identity

Rotate the direction of projection around the pole and integrate each
rotation against a radial measure. At fixed spatial position the same
polygon approximates the invariant mean in longitude, uniformly in the
initial phase. Comparing the two height laws then gives the formula.
-/
noncomputable section
namespace N18.Majority

namespace Spherical
open Real MeasureTheory Wheel Mean
open Radial (E lengthMass length_nonneg total)
open Harmonic (Z)
open Quadrature (step)

theorem integral_equip {ι : Type} [Fintype ι] [Nonempty ι] (F : ι → E → ℝ)
    (h : ∀ i, Integrable (F i)) :
    Integrable (fun x => equip ι (fun i => F i x)) ∧
    (∫ x, equip ι (fun i => F i x)) = equip ι (fun i => ∫ x, F i x) := by
  simp only [equip_eq]
  refine ⟨(integrable_finsetSum _ (fun i _ => h i)).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ (fun i _ => h i)]

def sample (m : ℕ) [NeZero m] (a b d : ℝ) (x : E) :=
  equip (CircleIx m) fun i => spun a b d (angle i) x

theorem sample_mean (m : ℕ) [NeZero m] (a b d : ℝ) :
    Integrable (sample m a b d) ∧
    (∫ x, sample m a b d x) = 2 * total pole * (√(a^2+b^2+d^2)/2) := by
  obtain ⟨i,h⟩ := integral_equip (fun i : CircleIx m => spun a b d (angle i))
    (fun i => (spun_mean ..).1)
  refine ⟨i,h.trans ?_⟩
  simp only [(spun_mean a b d _).2,Mean.fixed]
  ring

theorem sample_error (m : ℕ) [NeZero m] (a b d : ℝ) (x : E) :
    |lengthMass x * longitude (test a b d (Z x)) - sample m a b d x| ≤
      lengthMass x * ((|a| + |b|) * step m) := by
  obtain ⟨φ,h⟩ := phase_formula a b d x
  simp only [sample,h,(equip _).mul]
  rw [← mul_sub,abs_mul,abs_of_nonneg (length_nonneg x)]
  exact mul_le_mul_of_nonneg_left (polygon_error ..) (length_nonneg x)

theorem fine (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ (|a| + |b|)*step m ≤ ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((|a| + |b|)*π / (4*ε))
  have hp : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hm
  refine ⟨m,by exact_mod_cast hp,?_⟩
  rw [div_lt_iff₀ (by positivity)] at hm
  rw [step,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hm]

end Spherical

open Spherical in
theorem sphere_abs (a b d : ℝ) :
    height (fun z => longitude fun θ => |a * radius z * Real.cos θ +
      b * radius z * Real.sin θ + d*z|) = Real.sqrt (a^2+b^2+d^2)/2 := by
  refine transfer (mean_continuous a b d).continuousOn ?_
  intro ε he
  obtain ⟨m,hm,h⟩ := fine a b he
  let _ : NeZero m := ⟨hm.ne'⟩
  exact ⟨sample m a b d,(sample_mean ..).1,(sample_mean ..).2,fun x =>
    (sample_error ..).trans (mul_le_mul_of_nonneg_left h (Radial.length_nonneg x))⟩

#print axioms sphere_abs
end N18.Majority
