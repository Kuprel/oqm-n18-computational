import N18.Radial.ChartTinyRating

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Schur Bank Threshold N18.Interpolation.LabelLaw.Ball.Offers


open Real

section Comparison
variable {I : Type} [Fintype I] {h p q r v : I → ℝ}

theorem allowance_price (hp : ∀ i, 0 < p i) (hh : ∀ i, 0 ≤ h i) (q : I → ℝ) :
    (∑ i, h i*q i)^2 ≤ (∑ i, h i*p i) * allowance p h q := by
  let s (i : I) := √(h i/p i)
  have hs (i : I) : s i^2 = h i/p i :=
    Real.sq_sqrt (div_nonneg (hh i) (hp i).le)
  have h₁ (i : I) : s i*p i*(s i*q i) = h i*q i := by
    rw [mul_mul_mul_comm,← sq,hs,← mul_assoc,div_mul_cancel₀ _ (hp i).ne']
  have h₂ (i : I) : (s i*p i)^2 = h i*p i := by
    rw [mul_pow,hs,sq,← mul_assoc,div_mul_cancel₀ _ (hp i).ne']
  have h₃ (i : I) : (s i*q i)^2 = (h i/p i)*q i^2 := by rw [mul_pow,hs]
  simpa only [allowance,h₁,h₂,h₃] using (sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => s i*p i) (fun i => s i*q i))

theorem allowance_le (hp : ∀ i, 0 < p i) (h : ∀ i, r i ≤ v i) (q : I → ℝ) :
    allowance p r q ≤ allowance p v q :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (h i) (hp i).le) (sq_nonneg _)

theorem allowance_add (p r v q : I → ℝ) :
    allowance p (r+v) q = allowance p r q + allowance p v q := by
  simp only [allowance,Pi.add_apply,add_div,add_mul,sum_add_distrib]

theorem allowance_scale (p h q : I → ℝ) (z : ℝ) :
    allowance p (fun i => z*h i) q = z * allowance p h q := by
  simp only [allowance,mul_div_assoc,mul_assoc,mul_sum]

end Comparison

variable {A B D : Set Table} {d : Table → ℝ} {p u v r h : Axis → ℝ}

theorem Charges.widen (a : Charges A u) (le : ∀ i, u i ≤ v i) : Charges A v :=
  fun i => (a i).widen (le i)

theorem Charges.union (a : Charges A u) (b : Charges B v) : Charges (A ∪ B) (u+v) :=
  fun i => (a i).union (b i)

theorem Charges.pair (a : Charges A u) (b : Charges B v)
    (cover : ∀ x ∈ D, x ∈ A ∨ x ∈ B) : Charges D (u+v) :=
  fun i => (a i).pair (b i) cover

theorem Charges.strip (s b : Bool) (S : Strip) {l t : ℝ}
    (hl : l ≤ t) (hh : ∀ i, 0 ≤ h i)
    (cover : ∀ x ∈ A, ∃ R ∈ S.band l t, x = tag s b R ∧ ∀ i, mark i x ≤ h i) :
    Charges A (fun i => h i * (S.weight * (t-l))) := by
  intro i
  refine Major.strip s b S hl (hh i) ?_
  intro x hx
  obtain ⟨R,hr,e,g⟩ := cover x hx
  exact ⟨R,hr,e,g i⟩

theorem Rating.widen (a : Rating A d u p r) (hp : ∀ i, 0 < p i) (le : ∀ i, r i ≤ v i) :
    Rating A d u p v :=
  fun q hq => (a q hq).widen (div_le_div_of_nonneg_right (allowance_le hp le q) (by norm_num))

theorem Rating.restrict (a : Rating A d u p r) (sub : B ⊆ A) : Rating B d u p r :=
  fun q hq => (a q hq).restrict sub

theorem Rating.union (a : Rating A d u p r) (b : Rating B d u p v) :
    Rating (A ∪ B) d u p (r+v) := by
  intro q hq
  rw [allowance_add,add_div]
  exact (a q hq).union (b q hq)

theorem Rating.pair (a : Rating A d u p r) (b : Rating B d u p v)
    (cover : ∀ x ∈ D, x ∈ A ∨ x ∈ B) : Rating D d u p (r+v) :=
  (a.union b).restrict fun x hx => cover x hx

/-- A cell needs a single surplus inequality, with the upper feature
vector on that cell. The price supremum may depend on the eligible q. -/
theorem Rating.cell (hp : ∀ i, 0 < p i) (hh : ∀ i, 0 ≤ h i) {z : ℝ} (hz : 0 ≤ z)
    (pay : ∀ q, Eligible u q →
      Major A (fun x => bill mark q x - d x) (z*(∑ i, h i*q i)^2 / 2)) :
    Rating A d u p (fun i => z*(∑ j, h j*p j)*h i) := by
  intro q hq
  rw [allowance_scale,mul_assoc]
  exact (pay q hq).widen (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (allowance_price hp hh q) hz) (by norm_num))

theorem Eligible.le {q : Axis → ℝ} (hq : Eligible u q) {x : Table}
    (hh : ∀ i, mark i x ≤ h i) : bill mark q x ≤ ∑ i, h i*q i :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hh i) (hq i).1

theorem Eligible.cap {q : Axis → ℝ} (hq : Eligible u q)
    (hh : ∀ i, 0 ≤ h i) (zero : ∀ i, ¬partner i → h i = 0) :
    (∑ i, h i*q i) ≤ ∑ i, h i*u i := by
  refine sum_le_sum fun i _ => ?_
  by_cases e : partner i
  · exact mul_le_mul_of_nonneg_left ((hq i).2 e) (hh i)
  rw [zero i e,zero_mul,zero_mul]

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
