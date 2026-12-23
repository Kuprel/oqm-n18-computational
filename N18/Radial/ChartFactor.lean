import N18.Radial.ChartRates

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Bank
open Ranked Phase N18.Interpolation.LabelLaw.Ball.Offers Finset

variable {K : Type} [Fintype K]
    {ps : List Patch} {r : ℝ} {U : Rates} {rate base : Axis → ℝ}

def factor (H : K → Slices) (w : K → ℝ) (h : Bound U rate base)
    (ha : ps.all matchPair = true) (hu : ∀ i j, both r ps i j ≤ U i j)
    (hn : ∀ i k, 0 ≤ components (H i) k) :
    Factors Axis (contribution H r ps) w where
  H i := components (H i)
  A := north U
  B := south U
  rate := rate
  base := base
  charge := denom
  zero := equator
  extra i := residual (components (H i)) (w i)
  hH := hn
  hA i j := by unfold north; split; exact h.nn _ _; exact le_rfl
  hB i j := by unfold south; split; exact le_rfl; exact h.nn _ _
  hr := h.fee
  hb := h.flat
  hz i := by unfold equator; split <;> norm_num
  he _ := le_max_left _ _
  mass i := by
    rw [add_comm,← sub_le_iff_le_add]
    exact le_max_right _ _
  cap := h.all
  pair i j := by
    rw [← both_eq r ha H i j]
    simp only [partition]
    exact dominate hu (hn i) (hn j)

theorem factor_limit (H : K → Slices) (w : K → ℝ) (h : Bound U rate base)
    (ha : ps.all matchPair = true) (hu : ∀ i j, both r ps i j ≤ U i j)
    (hn : ∀ i k, 0 ≤ components (H i) k) (δ : ℝ) (i : Axis) :
    (factor H w h ha hu hn).limit δ i =
      rate i * (δ + ∑ k, residual (components (H k)) (w k)) +
      base i * ∑ k, ∑ j, equator j * components (H k) j := rfl

end Chart.Bank
end
end N18.Interpolation.LabelLaw.Ball
