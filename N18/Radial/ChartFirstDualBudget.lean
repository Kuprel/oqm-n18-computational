import N18.Radial.ChartFirstDualBound

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Ranked Finset Pay Fixed Bank Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


namespace Dual

variable {A : ArrayK} {r : ℝ} {ps : List Patch} {L : Layout} {E : Set Table}
  {δ : ℝ}

/-- The total selected north mass is at most the cut size plus the certified
excess. This estimate applies simultaneously at every rank. -/
theorem budget (h : Pay.Matrix A r ps) (hw : (∫ x in E, size L x ∂tableLaw) ≤ δ) :
    (∑ j, denom j * selected L E j) ≤ δ + mass (extra L) := by
  let f := L.weights.rule.fraction E
  have hm : (∑ j, denom j * selected L E j) =
      ∑ p, (∑ j, denom j * H L p j) * f p := by
    rw [moment_eq L E h]
    change (∑ j, denom j * ∑ p, H L p j * f p) = _
    simp only [mul_sum,sum_mul,mul_assoc]
    exact sum_comm
  rw [hm]
  rw [size_eq] at hw
  calc
    _ ≤ ∑ p, (f p * L.payload p + residual (H L p) (L.payload p)) := by
      refine sum_le_sum fun p _ => ?_
      have e : (∑ j, denom j * H L p j) ≤
          residual (H L p) (L.payload p) + L.payload p :=
        sub_le_iff_le_add.mp (le_max_right _ _)
      have u := mul_le_mul_of_nonneg_right e (L.weights.rule.range E p).1
      rw [add_mul,add_comm (_ * _) (_ * _),mul_comm (L.payload p)] at u
      exact u.trans (add_le_add le_rfl
        (mul_le_of_le_one_right (le_max_left _ _) (L.weights.rule.range E p).2))
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add hw (extra_ok L)

variable {R : Type} [Fintype R] [LinearOrder R] {F : Field}
  {γ t ε η e β : ℝ} {D V : R → Axis → ℝ}
  {a : Bool → R → Axis → ℝ}

theorem receipt (h : Pay.Matrix A r ps) (hd : ∀ i, L.dy i ≤ ε)
    (ha : MeasurableSet E) (hs : NorthSize.q (northTag ⁻¹' E) ∈ Icc (t + Layout.sizeError ε) δ)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    (hi : Integrable (realize F) tableLaw) (hu : (∫ x, realize F x ∂tableLaw) = 1)
    (hg : 0 ≤ γ) (fit : e + η ≤ γ*t) (hb : δ + mass (extra L) ≤ β)
    (hn : ∀ b k i, 0 ≤ a b k i)
    (hv : ∀ k i,
      (bound (charges A) (a true k i) β (Factors.running D true k) i +
        bound (charges A) (a false k i) β (Factors.running D false k) i) / 2 ≤ V k i)
    (paid : Receipted V (selected L E) (∫ x in E, net L F γ x ∂tableLaw) D e) :
    deficit ps r F E ≤ -η := by
  obtain ⟨hw,hm⟩ := selection L E h hd ha hs hr hp
  obtain ⟨X,hx,hc,he,paid⟩ := paid
  have ht : ∀ i j, Bank.both r ps i j = Bank.both r ps j i := fun _ _ => add_comm _ _
  have hw' : (∑ j, denom j * combine X j) ≤ β := by
    rw [he]
    exact (budget h hw.2).trans hb
  have hq := energy_bound ht h.covers hn hx hc hw' hv
  rw [he] at hq
  have hz := hm.trans hq
  have hd' := fit.trans (mul_le_mul_of_nonneg_left hw.1 hg)
  have u : (∫ x in E, realize F x ∂tableLaw) + (∫ x in Eᶜ, realize F x ∂tableLaw) = 1 :=
    (integral_add_compl ha hi).trans hu
  rw [show (∫ x in E, net L F γ x ∂tableLaw) =
    (∫ x in E, realize F x ∂tableLaw) - γ * ∫ x in E, size L x ∂tableLaw by
      unfold net
      rw [integral_sub hi.integrableOn ((size_int L).const_mul γ).integrableOn,
        integral_const_mul]] at paid
  unfold deficit
  linarith only [u,hz,hd',paid]

end Dual

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
