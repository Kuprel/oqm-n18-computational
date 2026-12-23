import N18.Radial.ChartFirstBasalEstimate
import N18.Radial.ChartFirstDirect

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Basal
open Ranked Bank Finset Mesh Chart.Lattice Pay N18.Interpolation.LabelLaw.Ball.Offers


section
variable (L : Layout) (E : Set Table)

def feature (i : Axis) := L.weights.rule.evaluate (fun k => Bank.components (columns L k) i)

def selected (i : Axis) := ∫ x in E, feature L i x ∂tableLaw

theorem components_eq :
    selected L E = Bank.components (aggregate (columns L) (L.weights.rule.fraction E)) := by
  funext i
  rw [selected,feature,← Weights.sum_eq]
  rfl

theorem mass_eq (s : L.Sites → ℝ) {r : ℝ} {ps : List Patch} (hp : ps.all matchPair = true) :
    applyRates (Bank.both r ps) (Bank.components (aggregate (columns L) s)) (Bank.components (aggregate (columns L) s)) =
      2 * ∑ p : L.Sites × L.Sites, s p.1 * s p.2 * contribution (columns L) r ps p := by
  rw [← expand_coupled,Bank.both_eq r hp (fun _ : Unit => aggregate (columns L) s) () ()]
  change coupled r ps _ + coupled r ps _ = _
  rw [two_mul]

variable {A : Fixed.ArrayK} {r : ℝ} {ps : List Patch}
  (h : Matrix A r ps) {ε t δ : ℝ}

include h in
theorem selection (hd : ∀ i, L.dy i ≤ ε)
    (ha : MeasurableSet E) (hs : NorthSize.q (northTag ⁻¹' E) ∈ Icc (t + Layout.sizeError ε) δ)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true) :
    (∫ x in E, size L x ∂tableLaw) ∈ Icc t δ ∧
    2 * coupled r ps (slices E) ≤ applyRates (Bank.both r ps) (selected L E) (selected L E) := by
  let Q := (estimate L hd).sample ha hs
  have g := Q.comparison hr hp
  rw [Grid.pad_eq (Lattice.support Bank.known_zero) (Lattice.support h.valid)] at g
  rw [size_eq,components_eq,mass_eq L _ h.valid]
  exact ⟨Q.size,mul_le_mul_of_nonneg_left g (by norm_num)⟩

theorem selected_le (i : Axis) : selected L E i ≤ First.selected L E i := by
  rw [selected,feature,First.selected,First.feature,← Weights.sum_eq,← Weights.sum_eq]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (L.weights.rule.range E k).1
  apply mul_le_mul_of_nonneg_right _ (L.weights.positive k).le
  exact (term_range L _ _ _ _ _).2

include h in
theorem cap_of_size (hw : (∫ x in E, size L x ∂tableLaw) ≤ δ) :
    ∀ i, row (system L h).A (selected L E) i ≤ (system L h).limit δ i := by
  intro i
  refine le_trans ?_ (First.cap_of_size L E h hw i)
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (selected_le L E j) ((system L h).hA i j)

end

section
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

end

end Chart.First.Basal
end
end N18.Interpolation.LabelLaw.Ball
