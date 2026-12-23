import N18.Harmonic.Candidate
import N18.HingeCost
/-!
# Cutting a density into the cells of a finite list
-/
noncomputable section
namespace N18.Harmonic
open Radial MeasureTheory
open scoped Classical

theorem finite_partition {X ι : Type} [MeasureSpace X] [Fintype ι] (k : X → ι)
    (cells : ι → Set X) (h : ∀ x i, x ∈ cells i ↔ k x = i)
    (hm : ∀ i, MeasurableSet (cells i)) (B : Set ι) (d : ℝ) {f : X → ℝ} (hf : Integrable f) :
    (∑ i, B.indicator (fun i => (∫ x, (cells i).indicator f x)/d) i) =
      (∫ x, (k ⁻¹' B).indicator f x)/d := by
  let g (i : ι) (x : X) := if i ∈ B then (cells i).indicator f x else 0
  have hg (i : ι) : Integrable (g i) := by
    by_cases hi : i ∈ B
    · simpa only [g,hi,↓reduceIte] using hf.indicator (hm i)
    · simp [g,hi]
  have eg (i) : B.indicator (fun i => (∫ x, (cells i).indicator f x)/d) i =
      (∫ x, g i x)/d := by
    by_cases hi : i ∈ B <;> simp [g,hi]
  simp only [eg]
  rw [← Finset.sum_div,← integral_finsetSum _ (fun i _ => hg i)]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [Finset.sum_eq_single_of_mem (k x) (Finset.mem_univ _)]
  · by_cases hx : k x ∈ B <;> simp [g,h,hx]
  · intro i _ hi
    simp [g,h,Ne.symm hi]

namespace Menu
variable (d : Finset Direction)
abbrev Label := (toProbes d).Label

def table (j : Bool) (k : Pattern d) : Label d :=
  (k,if j then !(answer d k pole) else answer d k pole)

def selected (B : Set (Label d)) (j : Bool) := pattern d ⁻¹' (table d j ⁻¹' B)

theorem selected_meas (B : Set (Label d)) (j : Bool) : MeasurableSet (selected d B j) := by
  have e : selected d B j = ⋃ k : ↥(table d j ⁻¹' B), cell d k := by
    ext x
    simp [selected,cell]
  rw [e]
  exact MeasurableSet.iUnion fun k => cell_meas d k

theorem select_one (B : Set (Label d)) (j : Bool) {f : E → ℝ} (hf : Integrable f) :
    (∑ k, (table d j ⁻¹' B).indicator (fun k => portion (cell d k) f) k) =
      portion (selected d B j) f :=
  finite_partition (pattern d) (cell d) (fun _ _ => Iff.rfl) (cell_meas d)
    (table d j ⁻¹' B) denom hf

abbrev SeedPair := Pattern d × Pattern d

def window (k : SeedPair d) := cell d k.1 ×ˢ cell d k.2
def boxes (f : JointDensity) (k : SeedPair d) := rectangle (cell d k.1) (cell d k.2) f

def selectedPair (B : Set (Label d)) (j : Bool) : Set (SeedPair d) :=
  (table d false ⁻¹' B) ×ˢ (table d j ⁻¹' B)

theorem select_pair (B : Set (Label d)) (j : Bool) {f : JointDensity} (hf : Integrable f) :
    (∑ k, (selectedPair d B j).indicator (boxes d f) k) =
      rectangle (selected d B false) (selected d B j) f := by
  let κ (z : E × E) := (pattern d z.1,pattern d z.2)
  have e (x : E × E) (i : SeedPair d) : x ∈ window d i ↔ κ x = i := by
    obtain ⟨k,t⟩ := i
    simp [window,κ,cell]
  have hm (i : SeedPair d) : MeasurableSet (window d i) := (cell_meas d _).prod (cell_meas d _)
  exact finite_partition κ (window d) e hm (selectedPair d B j) (denom^2) hf

theorem portion_cell (k : Pattern d) (f : E → ℝ) :
    portion (cell d k) f = weight d k f / 2 := by
  rw [portion,avg,denom,weight]
  ring

#print axioms select_pair
end Menu
end N18.Harmonic
