import N18.Radial.ChartMix

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart
open Mesh N18.Interpolation.LabelLaw.Ball.Offers Ranked Finset

variable {K L R : Type} [Fintype K]
    [Fintype L] [Fintype R] [LinearOrder R]
    {w m : K → ℝ} {t r δ γ : ℝ}
    {H : K → Slices} {ps : List Patch}
    {a : K → Split R} {D : R → L → ℝ} {z : L → ℝ}
    {v : R → L → ℝ}

def Over (H : K → Slices) (w : K → ℝ) (t δ r : ℝ) (ps : List Patch) (m : K → ℝ) :=
  (∀ i, 0 ≤ m i) ∧ ∀ s : K → ℝ, (∀ i, 0 ≤ s i) → (∀ i, s i ≤ 1) →
    (∑ i, s i * w i) ∈ Icc t δ →
    (∑ p : K × K, s p.1 * s p.2 * contribution H r ps p) + (∑ i, (1 - s i) * m i) ≤ 1

def Under (H : K → Slices) (w : K → ℝ) (δ r : ℝ) (ps : List Patch) (m : K → ℝ) :=
  ∀ s : K → ℝ, (∀ i, 0 ≤ s i) → (∀ i, s i ≤ 1) → (∑ i, s i * w i) ≤ δ →
    (∑ p : K × K, s p.1 * s p.2 * contribution H r ps p) ≤ ∑ i, s i * m i

theorem over_of_budget (hv : ∀ i, 0 ≤ m i) (hg : 0 ≤ γ)
    (h : Grid.Budget (contribution H r ps) w δ a D z (fun B =>
      (∑ i, max (m i) (B i + γ*w i)) ≤ 1 + γ*t)) : Over H w t δ r ps m := by
  obtain ⟨F,hc,hb⟩ := h
  exact ⟨hv,fun _ => F.cover hc.1 hc.2 hb hg⟩

theorem under_of_ceiling (h : Grid.Ceiling (contribution H r ps) w δ a D z v m) :
    Under H w δ r ps m := by
  obtain ⟨F,hc,hq,hp⟩ := h
  exact fun _ => F.cover_dual hc.1 hc.2 hq hp

variable {J : Type} [Fintype J] (P : Mix J) {r₀ : J → ℝ} {m₀ : J → K → ℝ}

theorem over_mix (h : ∀ j, Over H w t δ (r₀ j) ps (m₀ j)) :
    Over H w t δ (P.value r₀) ps (P.merge m₀) := by
  refine ⟨P.nonneg (fun j => (h j).1),?_⟩
  intro s hn hu hs
  have u (j : J) := (h j).2 s hn hu hs
  simp_rw [← expand_coupled] at u ⊢
  have v := P.mono u
  rw [P.add,P.joint_eq,P.sum_eq,P.const] at v
  exact v

theorem under_mix (h : ∀ j, Under H w δ (r₀ j) ps (m₀ j)) :
    Under H w δ (P.value r₀) ps (P.merge m₀) := by
  intro s hn hu hs
  have u (j : J) := h j s hn hu hs
  simp_rw [← expand_coupled] at u ⊢
  have v := P.mono u
  rw [P.joint_eq,P.sum_eq] at v
  exact v

end Chart
end
end N18.Interpolation.LabelLaw.Ball
