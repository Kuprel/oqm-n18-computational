import N18.Radial.ChartCurvatureRotation

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

structure Term where
  order : ℕ
  poly : P

namespace Term

def eval (a : Term) (x y : ℝ) := y ^ a.order * val x a.poly
def read (a : Term) (D : Rotation) (R : Frame) := a.eval (D.along R) (D.slope R)

def pair (a b : Term) := crossMean (a.order+b.order) (Power.mul a.poly b.poly)

theorem cont_read (a : Term) (D : Rotation) : Continuous (a.read D) :=
  (D.continuous_slope.pow a.order).mul ((cont a.poly).comp D.continuous_along)

theorem pair_eq (a b : Term) (D : Rotation) :
    (∫ R, a.read D R * b.read D R ∂uniform) = (a.pair b : ℝ) := by
  refine (D.invariant (fun x y => a.eval x y * b.eval x y)).trans ?_
  rw [pair,← crossMean_eq]
  refine integral_congr_ae (ae_of_all _ fun R => ?_)
  simp only [eval,pow_add,val_mul]
  ring

end Term

abbrev Wave := List Term

def wave (a : Wave) (D : Rotation) (R : Frame) := (a.map fun p => p.read D R).sum

def gram (a b : Wave) := (a.map fun p => (b.map (Term.pair p)).sum).sum

@[simp] theorem wave_cons (p : Term) (a : Wave) (D : Rotation) (R : Frame) :
    wave (p::a) D R = p.read D R + wave a D R := by
  simp [wave]

@[simp] theorem wave_nil (D : Rotation) (R : Frame) : wave [] D R = 0 := rfl

theorem wave_cont (a : Wave) (D : Rotation) : Continuous (wave a D) := by
  induction a with
  | nil => exact continuous_const
  | cons p a ih =>
    simp_rw [show wave (p::a) D = fun R => p.read D R + wave a D R by funext R; rw [wave_cons]]
    exact (p.cont_read D).add ih

theorem term_wave (p : Term) (b : Wave) (D : Rotation) :
    (∫ R, p.read D R * wave b D R ∂uniform) = ((b.map (Term.pair p)).sum : ℚ) := by
  induction b with
  | nil => simp
  | cons q b ih =>
    simp only [wave_cons,mul_add,List.map_cons,List.sum_cons,Rat.cast_add]
    rw [integral_add,Term.pair_eq,ih]
    · exact continuous_integrable ((p.cont_read D).mul (q.cont_read D))
    · exact continuous_integrable ((p.cont_read D).mul (wave_cont b D))

theorem gram_eq (a b : Wave) (D : Rotation) :
    (∫ R, wave a D R * wave b D R ∂uniform) = (gram a b : ℝ) := by
  induction a with
  | nil => simp [gram]
  | cons p a ih =>
    simp only [wave_cons,add_mul]
    rw [integral_add,term_wave,ih]
    · simp [gram]
    · exact continuous_integrable ((p.cont_read D).mul (wave_cont b D))
    · exact continuous_integrable ((wave_cont a D).mul (wave_cont b D))

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
