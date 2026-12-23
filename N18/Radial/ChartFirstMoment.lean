import N18.Radial.ChartFirstBound

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Ranked Bank Finset Mesh Chart.Lattice Pay N18.Interpolation.LabelLaw.Ball.Offers


variable (L : Layout) (E : Set Table)

def feature (i : Axis) := L.weights.rule.evaluate (fun k => Bank.components (L.columns k) i)

def size := L.weights.rule.evaluate L.payload

def net (F : Field) (γ : ℝ) (x : Table) := realize F x - γ * size L x

def selected (i : Axis) := ∫ x in E, feature L i x ∂tableLaw

theorem feature_int (i : Axis) : Integrable (feature L i) tableLaw :=
  L.weights.rule.evaluate_int _

theorem size_int : Integrable (size L) tableLaw := L.weights.rule.evaluate_int _

theorem moment_eq {A : Fixed.ArrayK} {r : ℝ} {ps : List Patch} (h : Matrix A r ps) :
    selected L E = (system L h).moments (L.weights.rule.fraction E) := by
  funext i
  rw [selected,feature,← Weights.sum_eq,Factors.moments]
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem size_eq :
    (∫ x in E, size L x ∂tableLaw) = ∑ k, L.weights.rule.fraction E k * L.payload k :=
  (Weights.sum_eq _ _ _).symm

theorem components_eq :
    selected L E = Bank.components (aggregate L.columns (L.weights.rule.fraction E)) := by
  funext i
  rw [selected,feature,← Weights.sum_eq]
  rfl

theorem mass_eq (s : L.Sites → ℝ) {r : ℝ} {ps : List Patch} (hp : ps.all matchPair = true) :
    applyRates (Bank.both r ps) (Bank.components (aggregate L.columns s)) (Bank.components (aggregate L.columns s)) =
      2 * ∑ p : L.Sites × L.Sites, s p.1 * s p.2 * contribution L.columns r ps p := by
  rw [← expand_coupled,Bank.both_eq r hp (fun _ : Unit => aggregate L.columns s) () ()]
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
  let C := L.assemble h.valid hd
  let Q := (C.weights.finite C.north C.values).sample ha hs
  have g := Q.comparison hr hp
  rw [Grid.pad_eq C.first C.second] at g
  rw [size_eq,components_eq,mass_eq L _ h.valid]
  exact ⟨Q.size,mul_le_mul_of_nonneg_left g (by norm_num)⟩

include h in
theorem cap_of_size (hw : (∫ x in E, size L x ∂tableLaw) ≤ δ) :
    ∀ i, row (system L h).A (selected L E) i ≤ (system L h).limit δ i := by
  rw [size_eq] at hw
  rw [moment_eq L E h]
  exact row_cap _ (fun j => (L.weights.rule.range E j).1)
    (fun j => (L.weights.rule.range E j).2) hw

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
