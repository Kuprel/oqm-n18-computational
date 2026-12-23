import N18.Radial.PriceSums
import N18.Radial.JointExpansion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Offers
open Ranked Finset

/-- A cut with a bounded mass at each of finitely many vertices. -/
structure Sample {K : Type} [Fintype K] (A : Set Table) (H : K → Slices) (w : K → ℝ)
    (t δ : ℝ) where
  s : K → ℝ
  nonneg : ∀ i, 0 ≤ s i
  upper : ∀ i, s i ≤ 1
  size : ∑ i, s i * w i ∈ Icc t δ
  dominates : major A (aggregate H s)

namespace Sample

variable {K I R : Type} [Fintype K] [Fintype I] [Fintype R] [LinearOrder R]
  {A : Set Table} {H : K → Slices} {w : K → ℝ} {r t δ : ℝ} {ps : List Patch}
  {d : Table → ℝ} (S : Sample A H w t δ)

theorem comparison (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true) :
    coupled r ps (slices A) ≤
      ∑ p : K × K, S.s p.1 * S.s p.2 * contribution H r ps p := by
  rw [← expand_coupled]
  exact coupled_mono S.dominates hr hp

variable (F : Factors I (contribution H r ps) w)
  {a : K → Split R} {z : I → ℝ} {D : R → I → ℝ} {m : K → ℝ} {γ : ℝ}

/-- Pay for the selected nodes directly when a lower bound is available. -/
theorem direct (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (hm : ∑ i, S.s i * m i ≤ ∫ x in A, d x ∂tableLaw)
    (h : ∀ k l, (∑ j, F.H j l * (a j).weights k) ≤ D k l)
    (cap : ∀ l, F.limit δ l ≤ z l)
    (hg : 0 ≤ γ)
    (budget : (∑ i, max 0 (F.cost (F.prices D z) a i + γ*w i - m i)) ≤ γ*t) :
    coupled r ps (slices A) ≤ ∫ x in A, d x ∂tableLaw := by
  refine (S.comparison hr hp).trans (le_trans ?_ hm)
  let e := fun i => max 0 (F.cost (F.prices D z) a i + γ*w i - m i)
  refine F.kernel.split_band (a := a) (e := e) (r := γ)
    (F.priced h cap) ?_ (fun _ => le_max_left _ _) hg budget S.nonneg S.upper S.size
  intro i
  change F.cost (F.prices D z) a i ≤ _
  have hi : F.cost (F.prices D z) a i + γ*w i - m i ≤ e i := le_max_right _ _
  linarith only [hi]

/-- Alternatively, charge the complement using an upper bound on its demand. -/
theorem outside (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (ha : MeasurableSet A) (hd : Integrable d tableLaw) (ht : (∫ x, d x ∂tableLaw) = 1)
    (hm : (∫ x in Aᶜ, d x ∂tableLaw) ≤ ∑ i, (1 - S.s i) * m i)
    (h : ∀ k l, (∑ j, F.H j l * (a j).weights k) ≤ D k l)
    (cap : ∀ l, F.limit δ l ≤ z l)
    (hg : 0 ≤ γ)
    (budget : (∑ i, max (m i) (F.cost (F.prices D z) a i + γ*w i)) ≤ 1 + γ*t) :
    coupled r ps (slices A) ≤ ∫ x in A, d x ∂tableLaw := by
  have hall := F.cover h cap budget hg S.nonneg S.upper S.size
  have total := integral_add_compl ha hd
  have hh := (add_le_add (S.comparison hr hp) hm).trans hall
  rw [← ht,← total] at hh
  exact le_of_add_le_add_right hh

end Sample
end Offers
end
end N18.Interpolation.LabelLaw.Ball
