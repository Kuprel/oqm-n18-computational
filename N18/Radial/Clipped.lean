import N18.Radial.Ranked
import Mathlib.Analysis.Convex.Jensen

namespace N18.Interpolation.Clipped
noncomputable section

open Finset
variable {E I : Type} [AddCommGroup E] [Module ℝ E]
  {s : Set E} {w : I → ℝ} {t : Finset I} {p : I → E}

/-- Replace the points with indices in L by their common weighted mean.
If L has zero weight we can use any point of the convex set. -/
theorem replace (hs : Convex ℝ s)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hu : ∑ i ∈ t, w i = 1)
    (hp : ∀ i ∈ t, p i ∈ s) (L : Finset I) (hl : L ⊆ t)
    [DecidableEq I] :
    ∃ y ∈ s, ∑ i ∈ t, w i • (if i ∈ L then y else p i) = ∑ i ∈ t, w i • p i := by
  have h₀ : ∀ i ∈ L, 0 ≤ w i := fun i hi => hw i (hl hi)
  have h₁ : ∀ i ∈ L, p i ∈ s := fun i hi => hp i (hl hi)
  have sub : ∃ y ∈ s, (∑ i ∈ L, w i) • y = ∑ i ∈ L, w i • p i := by
    rcases (sum_nonneg h₀).eq_or_lt with h|h
    · refine ⟨_,hs.sum_mem hw hu hp,?_⟩
      rw [← h,zero_smul]
      symm
      exact sum_eq_zero fun i hi => by rw [(sum_eq_zero_iff_of_nonneg h₀).mp h.symm i hi,zero_smul]
    · refine ⟨_,hs.centerMass_mem h₀ h h₁,?_⟩
      rw [centerMass, smul_inv_smul₀ h.ne']
  obtain ⟨y,hy,hLy⟩ := sub
  refine ⟨y,hy,?_⟩
  rw [← sum_sdiff hl,← sum_sdiff hl (f := fun i => w i • p i)]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [if_neg (mem_sdiff.mp hi).2]
  · rw [← hLy, sum_smul]
    exact sum_congr rfl fun i hi => by rw [if_pos hi]

/-- A quadratic correction centered at any y can give such a concave
minorant. The loss can be as large as the curvature bound times half the
squared diameter. -/
def Minorants (s : Set E) (f : E → ℝ) (A : ℝ) :=
  ∀ y ∈ s, ∃ g : E → ℝ, ConcaveOn ℝ s g ∧ f y = g y ∧
    ∀ x ∈ s, f x - A ≤ g x ∧ g x ≤ f x

/-- The floor can be applied at each vertex before interpolation. This
retains a positive budget even where the curvature correction is large. -/
theorem interpolate {f : E → ℝ} {A δ : ℝ}
    (hs : Convex ℝ s) (hl : ∀ x ∈ s, δ ≤ f x) (hm : Minorants s f A)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hu : ∑ i ∈ t, w i = 1)
    (hp : ∀ i ∈ t, p i ∈ s) :
    ∑ i ∈ t, w i * max δ (f (p i) - A) ≤ f (∑ i ∈ t, w i • p i) := by
  classical
  let L := t.filter (fun i => f (p i) - A ≤ δ)
  obtain ⟨y,hy,eq⟩ := replace hs hw hu hp L (filter_subset ..)
  obtain ⟨g,cv,hg,bounds⟩ := hm y hy
  have u : ∀ i ∈ t, (if i ∈ L then y else p i) ∈ s := by
    intro i hi
    split
    · exact hy
    · exact hp i hi
  have step := cv.le_map_sum hw hu u
  rw [eq] at step
  refine le_trans (sum_le_sum ?_) (step.trans (bounds _ (hs.sum_mem hw hu hp)).2)
  intro i hi
  rw [smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  by_cases j : i ∈ L
  · rw [if_pos j, max_eq_left (mem_filter.mp j).2, ← hg]
    exact hl _ hy
  · have h : δ ≤ f (p i) - A := le_of_not_ge fun e => j (mem_filter.mpr ⟨hi,e⟩)
    rw [if_neg j,max_eq_right h]
    exact (bounds _ (hp i hi)).1

variable {K : Type} [Fintype K]

/-- Apply the interpolation pointwise before summing the deficit of a cut.
The pair law may vary affinely across the parameter cell. Witnesses for the
different vertices may use entirely different rank assignments. -/
theorem cut {P : E → K × K → ℝ} {d : K → E → ℝ} {A δ : K → ℝ}
    (hs : Convex ℝ s) (hl : ∀ i, ∀ x ∈ s, δ i ≤ d i x)
    (hm : ∀ i, Minorants s (d i) (A i))
    (hw : ∀ i ∈ t, 0 ≤ w i) (hu : ∑ i ∈ t, w i = 1)
    (hp : ∀ i ∈ t, p i ∈ s)
    (law : ∀ k, P (∑ i ∈ t, w i • p i) k = ∑ i ∈ t, w i * P (p i) k)
    (B : Set K)
    (nodes : ∀ i ∈ t, trapped (P (p i)) B ≤
      ∑ k, B.indicator (fun j => max (δ j) (d j (p i) - A j)) k) :
    trapped (P (∑ i ∈ t, w i • p i)) B ≤
      ∑ k, B.indicator (fun j => d j (∑ i ∈ t, w i • p i)) k := by
  classical
  have eq : trapped (P (∑ i ∈ t, w i • p i)) B =
      ∑ i ∈ t, w i * trapped (P (p i)) B := by
    simp only [trapped, mul_sum]
    rw [sum_comm (s := t)]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : k.1 ∈ B ∧ k.2 ∈ B <;> simp [Set.indicator,h,law]
  rw [eq]
  refine le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (nodes i hi) (hw i hi)) ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  by_cases h : k ∈ B
  · simp only [Set.indicator_of_mem h]
    exact interpolate hs (hl k) (hm k) hw hu hp
  · simp [h]

theorem near_full {P : E → K × K → ℝ} {m : E → K → ℝ} {A δ : K → ℝ}
    (hs : Convex ℝ s) (hl : ∀ i, ∀ x ∈ s, δ i ≤ incidence (P x) i - m x i)
    (hm : ∀ i, Minorants s (fun x => incidence (P x) i - m x i) (A i))
    (hw : ∀ i ∈ t, 0 ≤ w i) (hu : ∑ i ∈ t, w i = 1)
    (hp : ∀ i ∈ t, p i ∈ s)
    (law : ∀ k, P (∑ i ∈ t, w i • p i) k = ∑ i ∈ t, w i * P (p i) k)
    (mass : ∀ x ∈ s, ∑ k, P x k = ∑ k, m x k)
    (B : Set K)
    (nodes : ∀ i ∈ t, trapped (P (p i)) Bᶜ ≤
      ∑ k, Bᶜ.indicator (fun j => max (δ j) (incidence (P (p i)) j - m (p i) j - A j)) k) :
    trapped (P (∑ i ∈ t, w i • p i)) B ≤
      ∑ k, B.indicator (m (∑ i ∈ t, w i • p i)) k := by
  let x := ∑ i ∈ t, w i • p i
  have h := cut (d := fun k y => incidence (P y) k - m y k)
    hs hl hm hw hu hp law Bᶜ nodes
  have partition : (∑ i, Bᶜ.indicator (fun j => incidence (P x) j - m x j) i) +
      (∑ i, m x i) = (∑ i, Bᶜ.indicator (incidence (P x)) i) + ∑ i, B.indicator (m x) i := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases e : i ∈ B <;> simp [e]
  linarith only [h,partition,mass x (hs.sum_mem hw hu hp),complement_identity (P x) B]

#print axioms interpolate
#print axioms cut
#print axioms near_full
end
end N18.Interpolation.Clipped
