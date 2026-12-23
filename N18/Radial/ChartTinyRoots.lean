import N18.Radial.ChartTinyTilt

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Power


/-- Synthetic division, with no exclusion at the division point. -/
def residualPoly (r : ℚ) (p : P) := (synthetic r p).2

theorem synthetic_eq (r : ℚ) (x : ℝ) (p : P) :
    val x p = ((synthetic r p).1 : ℝ) + (x-r)*val x (residualPoly r p) := by
  induction p with
  | nil => simp [val,residualPoly,synthetic]
  | cons a p ih =>
    rw [val,ih]
    simp only [residualPoly,synthetic,val,Rat.cast_add,Rat.cast_mul]
    ring

theorem factor {r : ℚ} {p : P} (h : val r p = 0) (x : ℝ) :
    val x p = (x-r) * val x (residualPoly r p) := by
  have e := synthetic_eq r r p
  rw [sub_self,zero_mul,add_zero,h] at e
  rw [synthetic_eq r x p,← e,zero_add]

theorem axis_zero {p : Ball.Data} (h : p.Signs) :
    val 0 p.R = 0 ∧ val 0 p.U = 0 ∧ val 0 p.V = 0 := by
  obtain ⟨_,_,hr⟩ := h.radial 0 (by norm_num)
  have hg := h.gap 0 (by norm_num)
  norm_num at hr hg
  rw [hr] at hg
  exact ⟨hr,by nlinarith [sq_nonneg (val 0 p.V)],by nlinarith [sq_nonneg (val 0 p.U)]⟩

theorem roots_zero {p : Ball.Data} (h : p.Signs) {r : ℚ}
    (hr : (r:ℝ) ∈ Icc (-1:ℝ) 1) (he : roots r = 0) :
    val r p.K = 0 ∧ val r p.L = 0 := by
  obtain ⟨_,_,ha⟩ := h.plus _ hr
  obtain ⟨_,_,hb⟩ := h.minus _ hr
  rw [he,zero_mul] at ha hb
  constructor <;> linarith only [ha,hb]

inductive Circle
  | axis
  | zero
  | half
  | outer
  deriving DecidableEq

namespace Circle

def straight : Circle → Bool
  | axis => true
  | _ => false

def root : Circle → ℚ
  | half => 1/2
  | outer => 37/40
  | _ => 0

def polarity : Circle → ℝ
  | half => -1
  | _ => 1

theorem polarity_sq (C : Circle) : C.polarity^2 = 1 := by
  cases C <;> norm_num [polarity]

theorem root_ok (C : Circle) : (C.root:ℝ) ∈ Icc (-1:ℝ) 1 ∧ roots C.root = 0 := by
  cases C <;> norm_num [root,roots]

def quotient (C : Circle) (p : P) := residualPoly C.root p

/-- Signed response per unit distance to the chosen root. The angular
offset is evaluated after reflection across the equator. -/
def slope (C : Circle) (p : Ball.Data) (x z u η : ℝ) :=
  if C.straight then
    val (η*x) (C.quotient p.R) - z * val (η*x) (C.quotient p.V) +
      u * (val (η*x) p.V - val (η*x) (C.quotient p.U))
  else
    C.polarity * (val x (C.quotient p.K) + η*z*val x (C.quotient p.L))

def response (s : Bool) (p : Ball.Data) (x z u : ℝ) :=
  if s then val x p.R - (u*val x p.U+(z-u*x)*val x p.V)
  else val x p.K + z*val x p.L

theorem direct_factor {p : Ball.Data} (h : p.Signs) (x z u η : ℝ) :
    response true p (η*x) z u = η*x * axis.slope p x z u η := by
  obtain ⟨hr,hu,hv⟩ := axis_zero h
  have f {q : P} (he : val 0 q = 0) :
      val (η*x) q = η*x*val (η*x) (axis.quotient q) := by
    simpa only [quotient,root,Rat.cast_zero,sub_zero] using
      factor (r := 0) (p := q) (by simpa using he) (η*x)
  simp only [response,slope,straight,if_true]
  linear_combination f hr - u * f hu - z * f hv

theorem ring_factor (C : Circle) (hc : C.straight = false)
    {p : Ball.Data} (h : p.Signs) (hp : p.parity = true) (x z u : ℝ)
    {η : ℝ} (he : η^2 = 1) :
    response false p (η*x) z u =
      η*C.polarity*(x-C.root)*C.slope p x z u η := by
  simp only [Data.parity,Bool.and_eq_true] at hp
  have e : val (η*x) p.K = η*val x p.K ∧ val (η*x) p.L = val x p.L := by
    rcases (show η = 1 ∨ η = -1 from sq_eq_one_iff.mp he) with hη|hη
    · simp [hη]
    · simp only [hη,neg_one_mul]
      exact ⟨Data.odd_eval hp.1.1.1.1 x,Data.eval_flip hp.1.1.1.2 x⟩
  obtain ⟨hk,hl⟩ := roots_zero h C.root_ok.1 C.root_ok.2
  simp only [response,Bool.false_eq_true,if_false,e.1,e.2,factor hk x,factor hl x,
    slope,hc,quotient]
  have hp' := C.polarity_sq
  generalize val x (residualPoly C.root p.K) = k
  generalize val x (residualPoly C.root p.L) = l
  linear_combination -η*(x-C.root)*(k + η*z*l)*hp' - (x-C.root)*z*l*he

theorem factorization (C : Circle) {p : Ball.Data} (h : p.Signs) (hp : p.parity = true)
    (x z u : ℝ) {η : ℝ} (he : η^2 = 1) :
    response C.straight p (η*x) z u =
      η*C.polarity*(x-C.root)*C.slope p x z u η := by
  by_cases hc : C = axis
  · subst C
    simpa only [straight,polarity,root,Rat.cast_zero,sub_zero,mul_one] using direct_factor h x z u η
  have hs : C.straight = false := by cases C <;> simp_all [straight]
  rw [hs]
  exact C.ring_factor hs h hp x z u he

end Circle

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
