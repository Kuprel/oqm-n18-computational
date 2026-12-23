import N18.Radial.JointSize

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Offers.Weights
open Ranked Finset

variable {K I R : Type} [Fintype K] [Fintype I] [Fintype R] [LinearOrder R]
  {H : K → Slices} {w : K → ℝ} {r t ε δ : ℝ} {ps : List Patch}
  {d : Table → ℝ} {W : Weights K} (B : W.Bound H w ε)
  (F : Factors I (contribution H r ps) w)
  {a : K → Split R} {z : I → ℝ} {D : R → I → ℝ} {m : K → ℝ} {γ : ℝ}

/-- A common grid for every measurable cut in a band of northern sizes. -/
structure Charge (F : Factors I (contribution H r ps) w)
    (a : K → Split R) (D : R → I → ℝ) (z : I → ℝ) (δ : ℝ) : Prop where
  masses : ∀ k l, (∑ j, F.H j l * (a j).weights k) ≤ D k l
  caps : ∀ l, F.limit δ l ≤ z l

include B

theorem direct (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (hd : Integrable d tableLaw) (hm : ∀ x, W.evaluate m x ≤ d x)
    (hc : Charge F a D z δ) (hg : 0 ≤ γ)
    (budget : (∑ i, max 0 (F.cost (F.prices D z) a i + γ*w i - m i)) ≤ γ*t)
    {E : Set Frame} (hs : NorthSize.q E ∈ Icc (t+ε) δ) : meets r ps d E := by
  intro A ha he
  rw [← he] at hs
  exact (B.sample ha hs).direct F hr hp (W.under hd hm A) hc.masses hc.caps hg budget

theorem outside (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (hd : Integrable d tableLaw) (ht : (∫ x, d x ∂tableLaw) = 1)
    (hm : ∀ x, d x ≤ W.evaluate m x) (hv : ∀ i, 0 ≤ m i)
    (hc : Charge F a D z δ) (hg : 0 ≤ γ)
    (budget : (∑ i, max (m i) (F.cost (F.prices D z) a i + γ*w i)) ≤ 1 + γ*t)
    {E : Set Frame} (hs : NorthSize.q E ∈ Icc (t+ε) δ) : meets r ps d E := by
  intro A ha he
  rw [← he] at hs
  exact (B.sample ha hs).outside F hr hp ha hd ht (W.complement hd hm hv ha)
    hc.masses hc.caps hg budget

end Offers.Weights
end
end N18.Interpolation.LabelLaw.Ball
