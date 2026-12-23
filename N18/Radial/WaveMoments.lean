import N18.Radial.WaveFactors

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Offers

namespace Node

def feature (p : Node) (i : Fin 7) (R : Frame) := p.weight (zed R)*Phase.wave i R

theorem feature_meas (p : Node) (i : Fin 7) : Measurable (p.feature i) :=
  (p.cont.comp zed_cont).measurable.mul (Phase.wave_meas i)

theorem feature_le (p : Node) (hp : p.valid = true) (i : Fin 7) (R : Frame) :
    |p.feature i R| ≤ p.weight (zed R) := by
  have hh := (p.range hp (zed R)).1
  rw [feature,abs_mul,abs_of_nonneg hh]
  exact mul_le_of_le_one_right hh (Phase.wave_bound i R)

theorem feature_int (p : Node) (hp : p.valid = true) (i : Fin 7) :
    Integrable (p.feature i) uniform := by
  refine Integrable.of_bound (p.feature_meas i).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun R => by
    rw [Real.norm_eq_abs]
    exact (p.feature_le hp i R).trans (p.range hp _).2

def coord (E : Set Frame) (p : Node) (i : Fin 7) : ℝ := ∫ R in E, p.feature i R ∂uniform

theorem coord_le (p : Node) (hp : p.valid = true) (E : Set Frame) (i : Fin 7) :
    |p.coord E i| ≤ p.coord E 0 := by
  unfold coord
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono (p.feature_int hp i).integrableOn.abs (p.feature_int hp 0).integrableOn ?_
  intro R
  have h : p.feature 0 R = p.weight (zed R) := by simp [feature, Phase.wave]
  rw [h]
  exact p.feature_le hp _ _

end Node

namespace Patch

def factor (p : Patch) (k : Bool) (i : Fin 7) (S : Frame) :=
  Phase.amplitude k p.a p.b p.c i * p.v.feature i S

theorem factors (p : Patch) (k : Bool) (R S : Frame) :
    p.density k (R,S) = ∑ i, p.u.feature i R * p.factor k i S := by
  simp only [density,Phase.angular_factor,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold Node.feature factor
  unfold Node.feature
  ring

def value (p : Patch) (k : Bool) (M : Node → Fin 7 → ℝ) (S : Frame) :=
  ∑ i, M p.u i * p.factor k i S

theorem line_int (p : Patch) (k : Bool) (hp : p.check = true) (S : Frame) :
    Integrable (fun R => p.density k (R,S)) uniform := by
  simp_rw [factors]
  exact integrable_finsetSum _ fun i _ =>
    (p.u.feature_int (p.checks hp).1 i).mul_const _

theorem line_eq (p : Patch) (k : Bool) (hp : p.check = true) (E : Set Frame) (S : Frame) :
    (∫ R in E, p.density k (R,S) ∂uniform) = p.value k (Node.coord E) S := by
  simp_rw [factors]
  rw [integral_finsetSum _ (fun i _ =>
    ((p.u.feature_int (p.checks hp).1 i).mul_const (p.factor k i S)).integrableOn)]
  simp only [integral_mul_const,value,Node.coord]

end Patch
end Offers

end
end N18.Interpolation.LabelLaw.Ball
