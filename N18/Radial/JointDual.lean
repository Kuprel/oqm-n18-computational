import N18.Radial.JointIncidence

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Offers
open Ranked Finset

def slack (r : ℝ) (ps : List Patch) (d : Table → ℝ) (x : Table) :=
  incidence r ps x - d x

theorem slack_int {r : ℝ} {ps : List Patch} (hp : ps.all Patch.check = true)
    {d : Table → ℝ} (hd : Integrable d tableLaw) :
    Integrable (slack r ps d) tableLaw :=
  (incidence_int hp r MeasurableSet.univ).1.sub hd

theorem complement_test {A : Set Table} (ha : MeasurableSet A) {ps : List Patch}
    (hp : ps.all Patch.check = true) {r : ℝ} (hn : coupled r ps (slices univ) = 1)
    {d : Table → ℝ} (hd : Integrable d tableLaw) (ht : (∫ x, d x ∂tableLaw) = 1) :
    coupled r ps (slices A) ≤ (∫ x in A, d x ∂tableLaw) ↔
    coupled r ps (slices Aᶜ) ≤ ∫ x in Aᶜ, slack r ps d x ∂tableLaw := by
  obtain ⟨i,e⟩ := incidence_int hp r ha.compl
  rw [dual_iff ha hp hn hd ht]
  unfold slack
  rw [integral_sub i.integrableOn hd.integrableOn,e]

theorem complement_size {E : Set Frame} (he : MeasurableSet E) :
    NorthSize.q Eᶜ = 1 - NorthSize.q E := by
  have h := integral_add_compl he NorthSize.weight_int
  rw [NorthSize.weight_mean] at h
  unfold NorthSize.q
  linarith

namespace Weights
variable {K I R : Type} [Fintype K] [Fintype I] [Fintype R] [LinearOrder R]
  {H : K → Slices} {w : K → ℝ} {r ε δ : ℝ} {ps : List Patch}
  {d : Table → ℝ} {W : Weights K} (B : W.Bound H w ε)
  (F : Factors I (contribution H r ps) w)
  {a : K → Split R} {z : I → ℝ} {D : R → I → ℝ} {m : K → ℝ}
  {v : R → I → ℝ}

include B

theorem dual (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (hn : coupled r ps (slices univ) = 1)
    (hd : Integrable d tableLaw) (ht : (∫ x, d x ∂tableLaw) = 1)
    (hm : ∀ x, W.evaluate m x ≤ slack r ps d x)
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
      (W.under (slack_int hp hd) hm Aᶜ))

end Weights
end Offers
end
end N18.Interpolation.LabelLaw.Ball
