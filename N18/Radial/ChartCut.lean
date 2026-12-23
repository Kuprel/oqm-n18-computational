import N18.Radial.ChartPrices

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart
open Mesh N18.Interpolation.LabelLaw.Ball.Offers Finset

variable {K I : Type} [Fintype K] [Fintype I] [DecidableEq K]
    {G : Grid I K} {W w m : K → ℝ} {t ε r δ : ℝ} {S : List Node}
    {H : K → Slices} {ps : List Patch} (C : Grid.Data G W w ε S H ps)
    {E : Set Frame} {d : Table → ℝ} {F : Field}
    (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (hd : Integrable d tableLaw) (ht : (∫ x, d x ∂tableLaw) = 1) (hf : Represents d F)

include C hr hp hd ht hf

theorem outside (h : Over H w t δ r ps m) (hm : Compare G W m F (fun a b => b ≤ a))
    (hs : NorthSize.q E ∈ Icc (t+ε) δ) : meets r ps d E := by
  intro A ha he
  rw [← he] at hs
  let B := C.weights.finite C.north C.values
  let Q := B.sample ha hs
  have g := Q.comparison hr hp
  rw [Grid.pad_eq C.first C.second] at g
  have u := h.2 Q.s Q.nonneg Q.upper Q.size
  have hh := C.weights.rule.complement_ae hd (C.weights.apply (transfer hf hm)) h.1 ha
  have e := (add_le_add g hh).trans u
  have htot := integral_add_compl ha hd
  rw [← ht,← htot] at e
  exact le_of_add_le_add_right e

theorem dual (hn : coupled r ps (slices univ) = 1)
    (h : Under H w δ r ps m) (hm : Compare G W m (difference r ps F) (· ≤ ·))
    (hs : 1-δ ≤ NorthSize.q E) : meets r ps d E := by
  intro A ha he
  have hem : MeasurableSet E := he ▸ (tag_meas true true) ha
  have c : NorthSize.q (northTag ⁻¹' Aᶜ) ∈ Icc (-ε+ε) δ := by
    rw [preimage_compl,he,neg_add_cancel]
    exact ⟨(NorthSize.range _).1,by rw [complement_size hem]; linarith⟩
  let B := C.weights.finite C.north C.values
  let Q := B.sample ha.compl c
  have g := Q.comparison hr hp
  rw [Grid.pad_eq C.first C.second] at g
  rw [complement_test ha hp hn hd ht]
  exact g.trans ((h Q.s Q.nonneg Q.upper Q.size.2).trans
    (C.weights.rule.under_ae (slack_int hp hd) (C.weights.apply (transfer (slack_rep hp hf r) hm)) Aᶜ))

end Chart
end
end N18.Interpolation.LabelLaw.Ball
