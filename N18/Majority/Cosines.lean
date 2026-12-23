import N18.Majority.Tube

/-! # Grid Fourier coordinates and their averages -/
noncomputable section
namespace N18.Majority.Wheel
open Real Mean Compass
open Quadrature (step)
open Harmonic (phi sg SignPair)
variable {m : ℕ}

def first (i : CircleIx m) := X (step m) (angle i)
def second (i : CircleIx m) := Y (step m) (angle i)
def features (i : CircleIx m) := phi (first i) (second i)

variable [NeZero m]

@[simp] theorem first_refl (i : CircleIx m) : first (refl i) = first i := by
  simp only [first,X,angle_refl,cos_add_two_pi,cos_neg]

@[simp] theorem second_refl (i : CircleIx m) : second (refl i) = second i := by
  simp only [second,Y,angle_refl,cos_two_mul,cos_add_two_pi,cos_neg]

theorem double_turn (m : ℕ) [NeZero m] : 2*rotation m m = π := by
  have h := pi_rotation m
  unfold rotation at *
  push_cast at h
  linarith only [h]

theorem second_quarter (i : CircleIx m) : second (i+(m:CircleIx m)) = -second i := by
  unfold second Y
  rw [cos_two_mul,angle_add cos_periodic,← cos_two_mul,mul_add,double_turn,
    cos_add_pi,neg_div]

theorem first_opposite (i : CircleIx m) (f : Bool) :
    first (i+opposite m f) = sg f * first i := (bearing f i).first

theorem second_opposite (i : CircleIx m) (f : Bool) :
    second (i+opposite m f) = second i := (bearing f i).second

theorem horizontal_zero : equip (CircleIx m) first = 0 := by
  have h := perm first (Equiv.addRight (opposite m true))
  change equip (CircleIx m) (fun i => first (i+opposite m true)) = _ at h
  simp only [first_opposite,sg,↓reduceIte,neg_one_mul,Mean.neg] at h
  linarith only [h]

theorem double_zero : equip (CircleIx m) second = 0 := by
  have h := perm second (Equiv.addRight (m:CircleIx m))
  change equip (CircleIx m) (fun i => second (i+(m:CircleIx m))) = _ at h
  simp only [second_quarter,Mean.neg] at h
  linarith only [h]

theorem cross_zero : equip (CircleIx m) (fun i => first i * second i) = 0 := by
  have h := perm (fun i => first i * second i) (Equiv.addRight (opposite m true))
  change equip (CircleIx m) (fun i => first (i+opposite m true) * second (i+opposite m true)) = _ at h
  simp only [first_opposite,second_opposite,sg,↓reduceIte,one_mul,neg_mul,Mean.neg] at h
  linarith only [h]

theorem features_avg (s : SignPair) :
    equip (CircleIx m) (fun i => features i s) = 1/4 := by
  have e (i : CircleIx m) : features i s =
      (1 + sg s.1 * first i + sg s.2 * second i + (sg s.1*sg s.2)*(first i*second i))/4 := by
    unfold features phi
    ring
  simp only [e,Mean.div,Mean.add,Mean.fixed,Mean.mul,horizontal_zero,double_zero,cross_zero,
    mul_zero,add_zero]

theorem rounded_angle {α : Type} {f : ℝ → α} (hf : Function.Periodic f (2*π))
    (p : CircleIx m × Offset m) (j : Fin 5) :
    f (angle (rounded p j)) = f (angle p.1 + Five.pos (step m) j) := angle_hop hf _ _

theorem rounded_first (p : CircleIx m × Offset m) (j : Fin 5) :
    first (rounded p j) = X (step m) (angle p.1 + Five.pos (step m) j) := by
  simp only [first,X,rounded_angle cos_periodic]

theorem rounded_second (p : CircleIx m × Offset m) (j : Fin 5) :
    second (rounded p j) = Y (step m) (angle p.1 + Five.pos (step m) j) := by
  simp only [second,Y,cos_two_mul,rounded_angle cos_periodic]

omit [NeZero m] in
theorem rounded_near (p : CircleIx m × Offset m) (j : Fin 5) :
    |actual p - (angle p.1 + Five.pos (step m) j)| ≤ 5*step m := by
  rw [actual,add_sub_add_left_eq_sub]
  exact near p.2 j

theorem rounded_bearing (p : CircleIx m × Offset m) (j : Fin 5) (f : Bool) :
    Bearing f (rounded p j+opposite m f) (angle p.1 + Five.pos (step m) j) := by
  constructor
  · rw [(bearing f _).horizontal,rounded_angle cos_periodic]
  · rw [(bearing f _).vertical,rounded_angle sin_periodic]

variable (hm : 500 ≤ m)

theorem E_first (p : CircleIx m × Offset m) :
    roundAt hm p.2 (fun j => first (rounded p j)) = Fence.ax (cos (actual p)) := by
  simp only [rounded_first]
  exact roundAt_X hm _ _

theorem E_second (p : CircleIx m × Offset m) :
    roundAt hm p.2 (fun j => second (rounded p j)) = Fence.ay (cos (actual p)) := by
  simp only [rounded_second,roundAt_Y,cos_two_mul,Fence.ay,actual]

#print axioms features_avg
#print axioms E_second
end N18.Majority.Wheel
