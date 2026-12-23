import N18.Majority.Wheel

/-! # Choosing the raw ray at either sign of the tilt -/
noncomputable section
namespace N18.Majority.Wheel
open Real Compass
open Quadrature (step step_bounds)
open Harmonic (Dir Ray sg U prob)

variable {m : ℕ} {rs : List Ray} {f : Bool} {i : CircleIx m} {φ : ℝ}

def raw (rs : List Ray) (i : CircleIx m) := rs.getD (folded i) default

def opposite (m : ℕ) (f : Bool) : CircleIx m :=
  if f then ((2*m:ℕ):CircleIx m) else 0

structure Bearing (f : Bool) (i : CircleIx m) (φ : ℝ) : Prop where
  horizontal : cos (angle i) = sg f * cos φ
  vertical : sin (angle i) = sg f * sin φ

variable [NeZero m]

theorem pi_rotation (m : ℕ) [NeZero m] : rotation m (2*m) = π := by
  rw [two_mul m]
  exact (step_bounds (NeZero.pos m)).2.2

theorem bearing (f : Bool) (i : CircleIx m) : Bearing f (i+opposite m f) (angle i) := by
  cases f
  · simp only [opposite,Bool.false_eq_true,↓reduceIte,add_zero]
    constructor <;> simp [sg]
  · simp only [opposite,↓reduceIte]
    constructor
    · rw [angle_add cos_periodic,pi_rotation,cos_add_pi];simp [sg]
    · rw [angle_add sin_periodic,pi_rotation,sin_add_pi];simp [sg]

theorem Bearing.add (h : Bearing f i φ) (r : ℕ) :
    Bearing f (i+(r:CircleIx m)) (φ+rotation m r) := by
  constructor
  · rw [angle_add cos_periodic,cos_add,cos_add,h.horizontal,h.vertical];ring
  · rw [angle_add sin_periodic,sin_add,sin_add,h.horizontal,h.vertical];ring

theorem Bearing.sub (h : Bearing f i φ) (r : ℕ) :
    Bearing f (i-(r:CircleIx m)) (φ-rotation m r) := by
  constructor
  · rw [angle_sub cos_periodic,cos_sub,cos_sub,h.horizontal,h.vertical];ring
  · rw [angle_sub sin_periodic,sin_sub,sin_sub,h.horizontal,h.vertical];ring

theorem Bearing.reflect (h : Bearing f i φ) : Bearing f (refl i) (-φ) := by
  constructor
  · rw [angle_refl,cos_add_two_pi,cos_neg,cos_neg,h.horizontal]
  · rw [angle_refl,sin_add_two_pi,sin_neg,sin_neg,h.vertical];ring

omit [NeZero m] in
theorem Bearing.first (h : Bearing f i φ) :
    X (step m) (angle i) = sg f * X (step m) φ := by
  unfold X
  rw [h.horizontal,mul_div_assoc]

omit [NeZero m] in
theorem Bearing.second (h : Bearing f i φ) :
    Y (step m) (angle i) = Y (step m) φ := by
  unfold Y
  rw [cos_two_mul,cos_two_mul,h.horizontal,mul_pow]
  have e : sg f ^ 2 = 1 := by cases f <;> norm_num [sg]
  rw [e,one_mul]

theorem first_fold (i : CircleIx m) :
    X (step m) (node m (folded i)) = X (step m) (angle i) := by
  unfold X
  rw [folded_angle cos_periodic cos_neg]

theorem second_fold (i : CircleIx m) :
    Y (step m) (node m (folded i)) = Y (step m) (angle i) := by
  unfold Y
  rw [cos_two_mul,cos_two_mul,folded_angle cos_periodic cos_neg]

theorem ray_checked (hs : aligned m rs = true) (i : CircleIx m) :
    (raw rs i).Valid ∧ |X (step m) (angle i)-(raw rs i).X| ≤ 1/U ∧
      |Y (step m) (angle i)-(raw rs i).Y| ≤ 1/U := by
  have hc := checked hs (show folded i < rs.length by rw [(shape hs).2.2];exact folded_lt i)
  rw [← first_fold,← second_fold]
  exact ⟨hc.valid,hc.dx,hc.dy⟩

def localPoint {b : Budget} {θ : ℝ} {d : Dir} (hs : aligned m rs = true)
    (h : Bearing d.flip i φ) (ha : |θ-φ| ≤ prob b.turn) : BeamPoint b θ d (raw rs i) :=
  ⟨φ,X (step m) φ,(ray_checked hs i).1,ha,normalized (shape hs).1 φ,
    by rw [← h.first];exact (ray_checked hs i).2.1⟩

#print axioms localPoint
end N18.Majority.Wheel
