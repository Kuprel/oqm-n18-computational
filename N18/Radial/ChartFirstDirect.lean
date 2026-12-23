import N18.Radial.ChartFirstMoment

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Ranked Bank Finset Mesh Chart.Lattice Pay N18.Interpolation.LabelLaw.Ball.Offers


/-- The exact feature integral is distributed across price layers.  Only the
selected moments, the upper ledger bounds and a total price error are needed. -/
def Receipted {R : Type} [Fintype R] (V : R → Axis → ℝ)
    (H : Axis → ℝ) (d : ℝ) (D : R → Axis → ℝ) (e : ℝ) :=
  ∃ X : R → Axis → ℝ, (∀ k i, 0 ≤ X k i) ∧ (∀ k i, X k i ≤ D k i) ∧
    combine X = H ∧ charge X V ≤ d + e

variable {R : Type} [Fintype R] [LinearOrder R]
  {A : Fixed.ArrayK} {r : ℝ} {ps : List Patch}
  {F : Field} {γ δ t ε η e : ℝ}
  {E : Set Table} {D V : R → Axis → ℝ} {z : Axis → ℝ}

theorem receipt_deficit (L : Layout) (h : Matrix A r ps) (hd : ∀ i, L.dy i ≤ ε)
    (ha : MeasurableSet E) (hs : NorthSize.q (northTag ⁻¹' E) ∈ Icc (t + Layout.sizeError ε) δ)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (hi : Integrable (realize F) tableLaw) (hu : (∫ x, realize F x ∂tableLaw) = 1)
    (hg : 0 ≤ γ) (fit : e + η ≤ γ*t)
    (hz : ∀ i, (system L h).limit δ i ≤ z i)
    (hv : ∀ k i, (system L h).prices D z k i ≤ V k i)
    (paid : Receipted V (selected L E) (∫ x in E, net L F γ x ∂tableLaw) D e) :
    deficit ps r F E ≤ -η := by
  obtain ⟨hw,hm⟩ := selection L E h hd ha hs hr hp
  obtain ⟨X,hx,hc,he,hb⟩ := paid
  have ht : ∀ i j, Bank.both r ps i j = Bank.both r ps j i := fun _ _ => add_comm _ _
  have hh : ∀ i j, Bank.both r ps i j ≤ (system L h).A i j + (system L h).B i j :=
    fun i j => (h.covers i j).trans_eq (Bank.partition _ i j).symm
  have hz' : ∀ i, row (system L h).A (combine X) i ≤ z i := by
    rw [he]
    exact fun i => (cap_of_size L E h hw.2 i).trans (hz i)
  have hq := energy_le (system L h) ht hh hx hc hz' hv
  rw [he] at hq
  have hz₁ := hm.trans hq
  have hd' := fit.trans (mul_le_mul_of_nonneg_left hw.1 hg)
  have u : (∫ x in E, realize F x ∂tableLaw) + (∫ x in Eᶜ, realize F x ∂tableLaw) = 1 :=
    (integral_add_compl ha hi).trans hu
  rw [show (∫ x in E, net L F γ x ∂tableLaw) =
    (∫ x in E, realize F x ∂tableLaw) - γ * ∫ x in E, size L x ∂tableLaw by
      unfold net
      rw [integral_sub hi.integrableOn ((size_int L).const_mul γ).integrableOn,
        integral_const_mul]] at hb
  unfold deficit
  linarith only [u,hz₁,hd',hb]

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
