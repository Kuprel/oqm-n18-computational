import N18.Radial.MeshEstimate

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Offers.Weights
open Ranked Finset

variable {K I R : Type} [Fintype K] [Fintype I] [Fintype R] [LinearOrder R]
  {H : K → Slices} {w : K → ℝ} {r t ε δ : ℝ} {ps : List Patch}
  {d : Table → ℝ} {W : Weights K} (B : W.Estimate H w ε)
  (F : Factors I (contribution H r ps) w)
  {a : K → Split R} {z : I → ℝ} {D : R → I → ℝ} {m : K → ℝ} {γ : ℝ}

include B

theorem Estimate.direct (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (hd : Integrable d tableLaw) (hm : ∀ᵐ x ∂tableLaw, W.evaluate m x ≤ d x)
    (hc : Charge F a D z δ) (hg : 0 ≤ γ)
    (budget : (∑ i, max 0 (F.cost (F.prices D z) a i + γ*w i - m i)) ≤ γ*t)
    {E : Set Frame} (hs : NorthSize.q E ∈ Icc (t+ε) δ) : meets r ps d E := by
  intro A ha he
  rw [← he] at hs
  exact (B.sample ha hs).direct F hr hp (W.under_ae hd hm A) hc.masses hc.caps hg budget

theorem Estimate.outside (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (hd : Integrable d tableLaw) (ht : (∫ x, d x ∂tableLaw) = 1)
    (hm : ∀ᵐ x ∂tableLaw, d x ≤ W.evaluate m x) (hv : ∀ i, 0 ≤ m i)
    (hc : Charge F a D z δ) (hg : 0 ≤ γ)
    (budget : (∑ i, max (m i) (F.cost (F.prices D z) a i + γ*w i)) ≤ 1 + γ*t)
    {E : Set Frame} (hs : NorthSize.q E ∈ Icc (t+ε) δ) : meets r ps d E := by
  intro A ha he
  rw [← he] at hs
  exact (B.sample ha hs).outside F hr hp ha hd ht (W.complement_ae hd hm hv ha)
    hc.masses hc.caps hg budget


variable {v : R → I → ℝ}

theorem Estimate.dual (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (hn : coupled r ps (slices univ) = 1)
    (hd : Integrable d tableLaw) (ht : (∫ x, d x ∂tableLaw) = 1)
    (hm : ∀ᵐ x ∂tableLaw, W.evaluate m x ≤ slack r ps d x)
    (hc : Charge F a D z δ)
    (hq : ∀ k l, F.prices D z k l ≤ v k l)
    (pay : ∀ i, F.cost v a i ≤ m i)
    {E : Set Frame} (hs : 1-δ ≤ NorthSize.q E) : meets r ps d E := by
  intro A ha he
  have hem : MeasurableSet E := he ▸ (tag_meas true true) ha
  have c : NorthSize.q (northTag ⁻¹' Aᶜ) ∈ Icc (-ε+ε) δ := by
    rw [preimage_compl,he,neg_add_cancel]
    exact ⟨(NorthSize.range _).1,by rw [complement_size hem]; linarith⟩
  let S := B.sample ha.compl c
  rw [complement_test ha hp hn hd ht]
  exact (S.comparison hr hp).trans
    ((F.cover_dual hc.masses hc.caps hq pay S.nonneg S.upper S.size.2).trans
      (W.under_ae (slack_int hp hd) hm Aᶜ))

end Offers.Weights
end
end N18.Interpolation.LabelLaw.Ball
