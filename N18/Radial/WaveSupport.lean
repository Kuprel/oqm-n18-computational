import N18.Radial.WaveGrid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Offers

def entry (i : Fin 9 × Fin 7) (R : Frame) :=
  (nodes i.1).feature i.2 R

def field (v : Vector9) (R : Frame) :=
  ∑ i : Fin 9 × Fin 7, v i.1 i.2 * entry i R

def pairing (v M : Vector9) :=
  ∑ i : Fin 9 × Fin 7, v i.1 i.2 * M i.1 i.2

theorem entry_int (i : Fin 9 × Fin 7) : Integrable (entry i) uniform :=
  (nodes i.1).feature_int (nodes_ok i.1) i.2

theorem field_int (v : Vector9) : Integrable (field v) uniform :=
  integrable_finsetSum _ fun i _ => (entry_int i).const_mul (v i.1 i.2)

theorem field_eq (v : Vector9) (E : Set Frame) :
    (∫ R in E, field v R ∂uniform) = pairing v (collect E) := by
  unfold field
  rw [integral_finsetSum _ fun i _ => ((entry_int i).const_mul (v i.1 i.2)).integrableOn]
  simp only [pairing,collect,entry,integral_const_mul,Node.coord]

theorem take_upper {E : Set Frame} (hE : MeasurableSet E) {f : Frame → ℝ}
    (hf : Integrable f uniform) :
    (∫ R in E, f R ∂uniform) ≤ ∫ R, max 0 (f R) ∂uniform := by
  rw [← integral_indicator hE]
  refine integral_mono (hf.indicator hE) ((integrable_zero _ _ _).sup hf) ?_
  intro R
  by_cases h : R ∈ E
  · rw [indicator_of_mem h]
    exact le_max_right _ _
  · rw [indicator_of_notMem h]
    exact le_max_left _ _

def InBox (M : Vector9) : Prop :=
  (∀ i j, |M i j| ≤ M i 0) ∧ ∀ i, M i 0 ≤ ((nodes i).mass:ℝ)

theorem collect_box {E : Set Frame} (hE : MeasurableSet E) : InBox (collect E) := by
  refine ⟨fun i j => (nodes i).coord_le (nodes_ok i) E j,?_⟩
  intro i
  unfold collect Node.coord
  refine (take_upper hE ((nodes i).feature_int (nodes_ok i) 0)).trans ?_
  rw [← (nodes i).mean (nodes_ok i)]
  refine le_of_eq (integral_congr_ae (ae_of_all _ fun R => ?_))
  simp [Node.feature,Phase.wave,max_eq_right ((nodes i).range (nodes_ok i) _).1]

def rebate (v : Vector9) (f : Frame → ℝ) :=
  ∫ R, max 0 (field v R - f R) ∂uniform

theorem support_cost (v : Vector9) {E : Set Frame} (hE : MeasurableSet E) {f : Frame → ℝ}
    (hf : Integrable f uniform) :
    pairing v (collect E) - rebate v f ≤ ∫ R in E, f R ∂uniform := by
  have he := take_upper hE ((field_int v).sub hf)
  change (∫ R in E, field v R - f R ∂uniform) ≤ rebate v f at he
  rw [integral_sub (field_int v).integrableOn hf.integrableOn,field_eq] at he
  linarith only [he]

end Offers

end
end N18.Interpolation.LabelLaw.Ball
