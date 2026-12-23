import N18.Radial.ChartCoverage

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart
open Mesh N18.Interpolation.LabelLaw.Ball.Offers

def realize (F : Field) (x : Table) :=
  F x.1.2 x.2 (latitude x.1.1) (longitude x.1.1)

theorem Represents.ae {d : Table → ℝ} {F : Field} (h : Represents d F) :
    d =ᵐ[tableLaw] realize F := by
  filter_upwards [almost] with x hx
  exact h _ hx x.1.2 x.2

def deficit (ps : List Patch) (r : ℝ) (F : Field) (A : Set Table) :=
  coupled r ps (slices A) + (∫ x in Aᶜ, realize F x ∂tableLaw) - 1

theorem Model.deficit_le {r : ℝ} {F : Field} {ps : List Patch} {d : Table → ℝ}
    (h : Model ps r d F) {A : Set Table} (ha : MeasurableSet A) :
    deficit ps r F A ≤ 0 ↔ coupled r ps (slices A) ≤ ∫ x in A, d x ∂tableLaw := by
  have e : (∫ x in Aᶜ, d x ∂tableLaw) = ∫ x in Aᶜ, realize F x ∂tableLaw :=
    integral_congr_ae (ae_restrict_of_ae h.exactness.ae)
  have ht := integral_add_compl ha h.int
  rw [h.unit] at ht
  unfold deficit
  rw [← e,← ht]
  constructor <;> intro v <;> linarith only [v]

namespace Panel

def test (P : Chart.Panel) (ps : List Patch) (A : Set Table) (x y : ℝ) :=
  deficit ps (P.ratio x) (P.surface x y) A

def Margins (P : Chart.Panel) (ps : List Patch) (l u : ℝ) :=
  ∀ A, MeasurableSet A → NorthSize.q (northTag ⁻¹' A) ∈ Icc l u →
    ∃ K L, 0 ≤ K ∧ 0 ≤ L ∧ Box.Square (P.test ps A) K L ∧
      ∀ i j, P.test ps A (Box.bit i) (Box.bit j) + (K+L)/8 ≤ 0

theorem Margins.bound {P : Chart.Panel} {ps : List Patch} {l u x y : ℝ}
    (h : P.Margins ps l u) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    {A : Set Table} (ha : MeasurableSet A) (hq : NorthSize.q (northTag ⁻¹' A) ∈ Icc l u) :
    deficit ps (P.ratio x) (P.surface x y) A ≤ 0 := by
  obtain ⟨K,L,hk,hl,hf,hv⟩ := h A ha hq
  exact (Box.square hx hy hk hl hf).trans (((Mix.pair hx hy).mono
    (fun j => hv j.1 j.2)).trans_eq ((Mix.pair hx hy).const 0))

end Panel
end Chart
end
end N18.Interpolation.LabelLaw.Ball
