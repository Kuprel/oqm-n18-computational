import N18.Radial.MosaicData

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mosaic

theorem coverage {p t : ℝ} (hp : p ∈ Icc (1/2:ℝ) (53/100)) (ht : t ∈ Icc (0:ℝ) 1) :
    Covered (sheets (model t)) (model t) t (2*p-1) := choose sheets_valid hp ht

def ForCells (P : ℝ → ℝ → Prop) : Prop :=
  ∀ m, ∀ z ∈ sheets m, ∀ w ∈ z.rows, w.mode = m →
    ∀ u ∈ w.runs, ∀ j < u.n, ∀ p t, p ∈ Icc (1/2:ℝ) (53/100) → t ∈ Icc (0:ℝ) 1 →
      model t = m → InCell w u j t (2*p-1) → P p t

theorem from_cells {P : ℝ → ℝ → Prop} (h : ForCells P)
    {p t : ℝ} (hp : p ∈ Icc (1/2:ℝ) (53/100)) (ht : t ∈ Icc (0:ℝ) 1) :
    P p t := by
  obtain ⟨z,hz,w,hw,hm,u,hu,j,hj,hc⟩ := coverage hp ht
  exact h _ z hz w hw hm u hu j hj p t hp ht rfl hc

end Mosaic

namespace Offers
open Threshold

def byCells : Prop :=
  Mosaic.ForCells fun p s =>
    ∀ (h : 1/2 ≤ p) (hq : p ≤ 53/100) (hs : s ∈ Icc (0:ℝ) 1),
      ∀ E, Shape E → paid h hq hs E

theorem cells_iff : byCells ↔ smallChecks := by
  constructor
  · intro hn p t hp hq ht
    exact Mosaic.from_cells hn ⟨hp,hq⟩ ht hp hq ht
  · intro hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq ht
    exact hn hp hq ht

end Offers

theorem below535_of_cells (hn : Offers.byCells) (hL : Offers.largerChecks)
    (bn : Bridge.smallChecks) (bL : Bridge.largerChecks)
    {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 107/200) : Quantum.ProjectiveOneBit p :=
  below535 (Offers.cells_iff.mp hn) hL bn bL h hq
end
end N18.Interpolation.LabelLaw.Ball
