import N18.Radial.PhaseIntegral
import N18.Radial.HatFunctions

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Offers

structure Node where
  l : ℚ
  m : ℚ
  r : ℚ

namespace Node
variable (p : Node)

def valid := decide (0 ≤ p.l ∧ p.l ≤ p.m ∧ p.m ≤ p.r ∧ p.r ≤ 1 ∧
  (p.l = p.m → p.l = 0) ∧ (p.m = p.r → p.m = 1))

theorem knots (hp : p.valid = true) : Hats.Knots p.l p.m p.r := by
  obtain ⟨a,b,c,e,f,g⟩ := of_decide_eq_true hp
  refine ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c,
    by exact_mod_cast e, ?_, ?_⟩
  · intro h
    exact_mod_cast f (by exact_mod_cast h)
  · intro h
    exact_mod_cast g (by exact_mod_cast h)

def weight (z : ℝ) := Hats.hat p.l p.m p.r |z|
def mass := (p.r-p.l)/2

theorem range (hp : p.valid = true) (z : ℝ) : 0 ≤ p.weight z ∧ p.weight z ≤ 1 :=
  Hats.hat_range (p.knots hp) _

theorem cont : Continuous p.weight :=
  (Hats.hat_cont _ _ _).comp continuous_abs

theorem integrable : Integrable (fun R => p.weight (zed R)) uniform :=
  continuous_integrable (p.cont.comp zed_cont)

theorem mean (hp : p.valid = true) :
    (∫ R, p.weight (zed R) ∂uniform) = (p.mass:ℝ) := by
  unfold mass
  push_cast
  exact Hats.hat_mean (p.knots hp)
end Node

structure Patch where
  u : Node
  v : Node
  straight : Bool
  positive : Bool
  a : ℚ
  b : ℚ
  c : ℚ

abbrev base := uniform.prod uniform

namespace Patch
variable (p : Patch)

def check := p.u.valid && p.v.valid && decide (0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c)

theorem checks (hp : p.check = true) :
    p.u.valid = true ∧ p.v.valid = true ∧ 0 ≤ (p.a:ℝ) ∧ 0 ≤ (p.b:ℝ) ∧ 0 ≤ (p.c:ℝ) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨u,v⟩,a,b,c⟩ := hp
  exact ⟨u,v,by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast c⟩

def mass := (p.a+p.b+p.c)*p.u.mass*p.v.mass

def density (k : Bool) (x : Frame × Frame) :=
  p.u.weight (zed x.1)*Phase.angular k p.a p.b p.c x.1 x.2 * p.v.weight (zed x.2)

theorem meas (k : Bool) : Measurable (p.density k) :=
  (((p.u.cont.comp zed_cont).measurable.comp measurable_fst).mul
    (Phase.angular_meas k measurable_fst measurable_snd _ _ _)).mul
      ((p.v.cont.comp zed_cont).measurable.comp measurable_snd)

theorem bounds (k : Bool) (hp : p.check = true) (x : Frame × Frame) :
    0 ≤ p.density k x ∧ p.density k x ≤ 2*p.a+2*p.b+5/2*p.c := by
  obtain ⟨hu,hv,ha,hb,hc⟩ := p.checks hp
  obtain ⟨h₁,h₂⟩ := Phase.angular_range k ha hb hc x.1 x.2
  obtain ⟨a,b⟩ := p.u.range hu (zed x.1)
  obtain ⟨c,d⟩ := p.v.range hv (zed x.2)
  exact ⟨mul_nonneg (mul_nonneg a h₁) c,
    (mul_le_of_le_one_right (mul_nonneg a h₁) d).trans ((mul_le_of_le_one_left h₁ b).trans h₂)⟩

theorem integrable (k : Bool) (hp : p.check = true) : Integrable (p.density k) base := by
  refine Integrable.of_bound (p.meas k).aestronglyMeasurable (2*p.a+2*p.b+5/2*p.c)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (p.bounds k hp x).1]
  exact (p.bounds k hp x).2

theorem mean (k : Bool) (hp : p.check = true) :
    (∫ x, p.density k x ∂base) = (p.mass:ℝ) := by
  obtain ⟨hu,hv,_⟩ := p.checks hp
  rw [integral_prod_symm _ (p.integrable k hp)]
  have he (S : Frame) : (∫ R, p.density k (R,S) ∂uniform) =
      ((p.a:ℝ)+p.b+p.c)*p.u.mass*p.v.weight (zed S) := by
    unfold density
    dsimp only
    rw [integral_mul_const,Phase.angular_mean k _ _ _ S p.u.integrable,p.u.mean hu]
  simp_rw [he]
  rw [integral_const_mul,p.v.mean hv]
  unfold mass
  push_cast
  rfl
end Patch
end Offers

end
end N18.Interpolation.LabelLaw.Ball
